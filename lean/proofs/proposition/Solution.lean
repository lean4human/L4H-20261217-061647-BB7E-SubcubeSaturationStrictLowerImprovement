-- Original Lean formalization licensed under CC BY 4.0.
-- The degree argument follows ElonSG's Lean4Human discussion on subcube saturation.
import Target
import Mathlib

open Function
open scoped BigOperators

def flip600 {d : ℕ} (u : V600 d) (i : Fin d) : V600 d :=
  update u i (!u i)

theorem flip600_ne {d : ℕ} (u : V600 d) (i : Fin d) : flip600 u i ≠ u := by
  intro h
  have hi := congrFun h i
  cases hb : u i <;> simp [flip600,hb] at hi

theorem flip600_injective {d : ℕ} (u : V600 d) : Injective (flip600 u) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  cases hb : u i <;> simp [flip600,hne,hb] at hi

theorem flip600_involutive {d : ℕ} (u : V600 d) (i : Fin d) :
    flip600 (flip600 u i) i = u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip600]
  · simp [flip600,h]

theorem flip600_comm {d : ℕ} (u : V600 d) (i j : Fin d) :
    flip600 (flip600 u i) j = flip600 (flip600 u j) i := by
  by_cases hij : i = j
  · subst j
    rfl
  · funext k
    by_cases hi : k = i
    · subst k
      simp [flip600,hij]
    · by_cases hj : k = j
      · subst k
        simp [flip600,Ne.symm hij]
      · simp [flip600,hi,hj]

theorem card_diff_eq_one_iff_flip600 {d : ℕ} (u v : V600 d) :
    (Finset.univ.filter fun i => u i ≠ v i).card = 1 ↔ ∃ i, flip600 u i = v := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    apply Exists.intro i
    funext j
    have hd (k : Fin d) : u k ≠ v k ↔ k = i := by
      simpa using (Finset.ext_iff.mp hi k)
    by_cases hj : j = i
    · subst j
      have hne := (hd i).mpr rfl
      cases hu : u i <;> cases hv : v i <;> simp_all [flip600]
    · have he : u j = v j := by
        by_contra hn
        exact hj ((hd j).mp hn)
      simpa [flip600,hj] using he
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst j
      cases h : u i <;> simp [flip600,h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp [flip600, hj]

theorem edge600_flip {d : ℕ} (u : V600 d) (i : Fin d) :
    {u, flip600 u i} ∈ cube600 d := by
  apply Finset.mem_biUnion.mpr
  refine ⟨u, Finset.mem_univ _, Finset.mem_image.mpr ⟨flip600 u i, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (card_diff_eq_one_iff_flip600 _ _).2 ⟨i,rfl⟩⟩

theorem edge600_iff_flip {d : ℕ} (u v : V600 d) :
    {u, v} ∈ cube600 d ↔ ∃ i, flip600 u i = v := by
  constructor
  · intro he
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp he
    obtain ⟨y, hy, hp⟩ := Finset.mem_image.mp hx
    obtain ⟨i, rfl⟩ := (card_diff_eq_one_iff_flip600 x y).mp (Finset.mem_filter.mp hy).2
    have hu : u ∈ ({x, flip600 x i} : Finset (V600 d)) := by rw [hp]; simp
    have hv : v ∈ ({x, flip600 x i} : Finset (V600 d)) := by rw [hp]; simp
    have hneq : u ≠ v := by
      intro h
      subst v
      have hh : x ∈ ({u,u} : Finset (V600 d)) := by rw [← hp]; simp
      have hhi : flip600 x i ∈ ({u,u} : Finset (V600 d)) := by rw [← hp]; simp
      simp at hh hhi
      exact flip600_ne x i (hhi.trans hh.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | h₁
    · rcases hv with he | rfl
      · exact (hneq he.symm).elim
      · exact ⟨i,rfl⟩
    · rcases hv with rfl | h₂
      · rw [h₁]
        exact ⟨i, flip600_involutive v i⟩
      · exact (hneq (h₁.trans h₂.symm)).elim
  · rintro ⟨i,rfl⟩
    exact edge600_flip u i


private theorem doubleFlip_diff {d : ℕ} (u : V600 d) {i j : Fin d} (hij : i ≠ j)
    (k : Fin d) : flip600 (flip600 u i) j k ≠ u k ↔ k = i ∨ k = j := by
  by_cases hi : k = i
  · subst k
    cases hb : u i <;> simp [flip600, hij, hb]
  · by_cases hj : k = j
    · subst k
      cases hb : u j <;> simp [flip600, hi, hb]
    · simp [flip600, hi, hj]

/-- A four-cycle of cube edges must have parallel opposite edges. -/
theorem cube600_fourCycle_parallel {d : ℕ} {u : V600 d} {i j k l : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjl : j ≠ l)
    (h : flip600 (flip600 u i) k = flip600 (flip600 u j) l) :
    k = j ∧ l = i := by
  have hdir (r : Fin d) : (r = i ∨ r = k) ↔ (r = j ∨ r = l) := by
    rw [← doubleFlip_diff u hik, ← doubleFlip_diff u hjl, h]
  have hl : l = i := by
    rcases (hdir i).mp (Or.inl rfl) with he | he
    · exact (hij he).elim
    · exact he.symm
  have hk : k = j := by
    rcases (hdir j).mpr (Or.inl rfl) with he | he
    · exact (hij he.symm).elim
    · exact he.symm
  exact ⟨hk, hl⟩


theorem edge600_two_endpoints {d : ℕ} {u v x y : V600 d}
    (h : ({u, v} : Finset _) = {x, y}) (hne : u ≠ v) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hu : u ∈ ({x, y} : Finset _) := by rw [← h]; simp
  have hv : v ∈ ({x, y} : Finset _) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hx | hy <;> rcases hv with hx' | hy'
  · exact (hne (hx.trans hx'.symm)).elim
  · exact Or.inl ⟨hx, hy'⟩
  · exact Or.inr ⟨hy, hx'⟩
  · exact (hne (hy.trans hy'.symm)).elim

theorem edge600_ne {d : ℕ} {u v : V600 d}
    (he : {u,v} ∈ cube600 d) : u ≠ v := by
  obtain ⟨i, hi⟩ := (edge600_iff_flip _ _).mp he
  intro h
  exact flip600_ne u i (hi.trans h.symm)

theorem embed600_preserves_edges {m d : ℕ} {f : V600 m → V600 d}
    (h : copy600 f ⊆ cube600 d) {u v : V600 m} (he : {u,v} ∈ cube600 m) :
    {f u,f v} ∈ cube600 d := by
  apply h
  unfold copy600
  exact Finset.mem_image.mpr ⟨_, he, by simp⟩

/-- The image of any source coordinate square has the same directions on opposite edges. -/
theorem embed600_square {m d : ℕ} {f : V600 m → V600 d}
    (hf : Injective f) (hsub : copy600 f ⊆ cube600 d) (u : V600 m)
    {i j : Fin m} (hij : i ≠ j) {p q : Fin d}
    (hp : flip600 (f u) p = f (flip600 u i))
    (hq : flip600 (f u) q = f (flip600 u j)) :
    p ≠ q ∧ f (flip600 (flip600 u i) j) = flip600 (flip600 (f u) p) q := by
  have hpq : p ≠ q := by
    intro he
    have h := hp.symm.trans (he ▸ hq)
    exact hij (flip600_injective u (hf h))
  obtain ⟨k,hk⟩ := (edge600_iff_flip _ _).mp
    (embed600_preserves_edges hsub (edge600_flip (flip600 u i) j))
  obtain ⟨l,hl⟩ := (edge600_iff_flip _ _).mp
    (embed600_preserves_edges hsub (edge600_flip (flip600 u j) i))
  rw [flip600_comm u j i] at hl
  rw [← hp] at hk
  rw [← hq] at hl
  have hpk : p ≠ k := by
    intro h
    subst k
    rw [flip600_involutive] at hk
    have hsrc := hf hk
    have harg := congrArg (fun v => flip600 v j) hsrc
    rw [flip600_involutive] at harg
    exact hij (flip600_injective u harg.symm)
  have hql : q ≠ l := by
    intro h
    subst l
    rw [flip600_involutive, flip600_comm u i j] at hl
    have hsrc := hf hl
    have harg := congrArg (fun v => flip600 v i) hsrc
    rw [flip600_involutive] at harg
    exact hij (flip600_injective u harg)
  obtain ⟨rfl, _⟩ := cube600_fourCycle_parallel hpq hpk hql (hk.trans hl.symm)
  exact ⟨hpq, hk.symm⟩

def dirs600 {d : ℕ} (F : G600 d) (u : V600 d) : Finset (Fin d) :=
  Finset.univ.filter fun i => {u,flip600 u i} ∈ F

def routes600 {d : ℕ} (F : G600 d) (u : V600 d) (p : Fin d) : Finset (Fin d) :=
  (dirs600 F u).filter fun q =>
    p ∈ dirs600 F (flip600 u q) ∧ q ∈ dirs600 F (flip600 u p)

private theorem copy_edge_mem {d m : ℕ} {f : V600 m → V600 d}
    {x y : V600 m} (hxy : {x,y} ∈ cube600 m) : {f x,f y} ∈ copy600 f := by
  unfold copy600
  exact Finset.mem_image.mpr ⟨_, hxy, by simp⟩

/-- Each missing edge has at least m-1 U-shaped detours in distinct directions. -/
theorem detours600 {d m : ℕ} {F : G600 d}
    (hs : sat600 (cube600 d) (subs600 d m) F) (u : V600 d) (p : Fin d)
    (hp : p ∉ dirs600 F u) : m - 1 ≤ (routes600 F u p).card := by
  classical
  let v := flip600 u p
  have hn : ({u, v} : Finset _) ∉ F := fun h =>
    hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨c, hc, hinc⟩ := hs.2.2 _ (edge600_flip u p) hn
  obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hc
  have hf : Injective f := (Finset.mem_filter.mp hf').2.1
  have hsub := (Finset.mem_filter.mp hf').2.2
  have he : ({u,v} : Finset _) ∈ copy600 f := by
    by_contra hnot
    exact hs.2.1 _ hc (fun e he' => by
      rcases Finset.mem_insert.mp (hinc he') with h | h
      · exact (hnot (h ▸ he')).elim
      · exact h)
  obtain ⟨e, he', hmap⟩ := Finset.mem_image.mp he
  obtain ⟨x, _, hxx⟩ := Finset.mem_biUnion.mp he'
  obtain ⟨y, hyy, rfl⟩ := Finset.mem_image.mp hxx
  have hxy := (Finset.mem_filter.mp hyy).2
  have hor := edge600_two_endpoints (by simpa using hmap.symm)
    (show u ≠ v from Ne.symm (flip600_ne u p))
  have hor' : ∃ a b : V600 m, f a = u ∧ f b = v ∧
      (Finset.univ.filter fun i => a i ≠ b i).card = 1 := by
    rcases hor with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨x,y,hx.symm,hy.symm,hxy⟩
    · exact ⟨y,x,hy.symm,hx.symm,by simpa [ne_comm] using hxy⟩
  obtain ⟨a,b,ha,hb,hab⟩ := hor'
  obtain ⟨i,rfl⟩ := (card_diff_eq_one_iff_flip600 _ _).mp hab
  have hflip : flip600 (f a) p = f (flip600 a i) := by rw [ha,hb]
  have hdir (j : Fin m) : ∃ q, flip600 u q = f (flip600 a j) := by
    rw [← ha]
    exact (edge600_iff_flip _ _).mp (embed600_preserves_edges hsub (edge600_flip a j))
  let g (j : Fin m) := (hdir j).choose
  have hg (j : Fin m) : flip600 u (g j) = f (flip600 a j) := (hdir j).choose_spec
  have hgi : Injective g := by
    intro j k h
    exact flip600_injective a (hf ((hg j).symm.trans (h ▸ hg k)))
  have hmem {x y : V600 m} (hxy' : {x,y} ∈ cube600 m)
      (hneq : ¬ ((x = a ∧ y = flip600 a i) ∨ (x = flip600 a i ∧ y = a))) :
      {f x,f y} ∈ F := by
    rcases Finset.mem_insert.mp (hinc (copy_edge_mem hxy')) with he | he
    · change {f x, f y} = {u, v} at he
      rw [← hb, ← ha] at he
      have h := edge600_two_endpoints he (fun h => edge600_ne hxy' (hf h))
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact (hneq (Or.inl ⟨hf h₁,hf h₂⟩)).elim
      · exact (hneq (Or.inr ⟨hf h₁,hf h₂⟩)).elim
    · exact he
  let J := (Finset.univ : Finset (Fin m)).erase i
  have hcard : (J.image g).card = m - 1 := by
    rw [Finset.card_image_of_injective _ hgi, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  rw [← hcard]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
  have hq' : flip600 (f a) (g j) = f (flip600 a j) := by rw [ha, hg]
  obtain ⟨_,hsquare⟩ := embed600_square hf hsub a (Ne.symm hj') hflip hq'
  rw [ha] at hsquare
  have hfirst := hmem (edge600_flip a j) (by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hj' (flip600_injective a h)
    · exact flip600_ne a i h.symm)
  have hmiddle := hmem (edge600_flip (flip600 a j) i) (by
    simp only [flip600_ne a j, false_and, false_or]
    exact fun h => hj' (flip600_injective a h.1))
  have hlast := hmem (edge600_flip (flip600 a i) j) (by
    simp only [flip600_ne a i, false_and, false_or]
    intro h
    have hx := congrArg (fun u => flip600 u j) h.2
    rw [flip600_involutive] at hx
    exact hj' (flip600_injective a hx.symm))
  rw [ha, ← hg] at hfirst
  rw [flip600_comm a j i, hsquare, ← hg, flip600_comm u p (g j)] at hmiddle
  rw [hb, hsquare] at hlast
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiddle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩

theorem dirs600_mem {d : ℕ} {F : G600 d} {u : V600 d} {i : Fin d} :
    i ∈ dirs600 F u ↔ {u, flip600 u i} ∈ F := by
  simp [dirs600]

theorem dirs600_flip_symm {d : ℕ} {F : G600 d} {u : V600 d} {i : Fin d} :
    i ∈ dirs600 F (flip600 u i) ↔ i ∈ dirs600 F u := by
  simp only [dirs600_mem, flip600_involutive]
  rw [Finset.pair_comm]

def highDirs600 {d : ℕ} (F : G600 d) (t : ℕ) (u : V600 d) : Finset (Fin d) :=
  (dirs600 F u).filter fun i => t < (dirs600 F (flip600 u i)).card

theorem heavyNeighbors600 {d m t : ℕ} {F : G600 d}
    (hs : sat600 (cube600 d) (subs600 d m) F) (hd : t*t+t < d)
    (u : V600 d) (hu : (dirs600 F u).card ≤ t) :
    m - 1 ≤ (highDirs600 F t u).card := by
  classical
  let lowDirs := (dirs600 F u).filter fun j => (dirs600 F (flip600 u j)).card ≤ t
  let forbidden := dirs600 F u ∪ lowDirs.biUnion fun j => dirs600 F (flip600 u j)
  have hlow : lowDirs.card ≤ t := (Finset.card_filter_le _ _).trans hu
  have hbound : forbidden.card ≤ t*t+t := by
    calc
      forbidden.card ≤ (dirs600 F u).card +
          (lowDirs.biUnion fun j => dirs600 F (flip600 u j)).card := Finset.card_union_le _ _
      _ ≤ t + ∑ j ∈ lowDirs, (dirs600 F (flip600 u j)).card :=
        Nat.add_le_add hu Finset.card_biUnion_le
      _ ≤ t + ∑ _j ∈ lowDirs, t := Nat.add_le_add_left
        (Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2) _
      _ ≤ t*t+t := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [Nat.add_comm t]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right t hlow) t
  have hmissing : ∃ p : Fin d, p ∉ forbidden := by
    by_contra! hall
    have he : forbidden = Finset.univ := Finset.eq_univ_of_forall hall
    rw [he, Finset.card_univ, Fintype.card_fin] at hbound
    exact (Nat.not_le.mpr hd) hbound
  obtain ⟨p, hp⟩ := hmissing
  have hp' : p ∉ dirs600 F u := fun h => hp (Finset.mem_union_left _ h)
  refine (detours600 hs u p hp').trans (Finset.card_le_card ?_)
  intro q hq
  obtain ⟨hqu, hqp, _⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_filter.mpr
  refine ⟨hqu, ?_⟩
  by_contra! hq
  have hq' : q ∈ lowDirs := Finset.mem_filter.mpr ⟨hqu, hq⟩
  exact hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq', hqp⟩))

theorem dirs600_min_degree {d m : ℕ} {F : G600 d}
    (hs : sat600 (cube600 d) (subs600 d m) F) (hm : m ≤ d) (u : V600 d) :
    m - 1 ≤ (dirs600 F u).card := by
  by_contra! h
  have hp : ∃ p : Fin d, p ∉ dirs600 F u := by
    by_contra! hall
    rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨p,hp⟩ := hp
  have hr := detours600 hs u p hp
  exact (Nat.not_le.mpr h) (hr.trans (Finset.card_filter_le _ _))


private theorem tight_dirs_used {d m : ℕ} {F : G600 d}
    (hs : sat600 (cube600 d) (subs600 d m) F) {u : V600 d} {p q : Fin d}
    (htu : (dirs600 F u).card = m - 1)
    (hp : p ∉ dirs600 F u) (hq : q ∈ dirs600 F u) : q ∈ routes600 F u p := by
  have hsub : routes600 F u p ⊆ dirs600 F u := Finset.filter_subset _ _
  have he := Finset.eq_of_subset_of_card_le hsub (htu ▸ detours600 hs u p hp)
  rw [he]
  exact hq

/-- Every neighbor of a tight vertex uses all directions missing at the tight vertex. -/
theorem tightNeighbor_degree {d m : ℕ} {F : G600 d}
    (hs : sat600 (cube600 d) (subs600 d m) F) {u : V600 d} {q : Fin d}
    (htu : (dirs600 F u).card = m - 1) (hq : q ∈ dirs600 F u) :
    d - (m - 1) ≤ (dirs600 F (flip600 u q)).card := by
  have hsub : (Finset.univ \ dirs600 F u) ⊆ dirs600 F (flip600 u q) := by
    intro p hp
    exact (Finset.mem_filter.mp (tight_dirs_used hs htu (Finset.mem_sdiff.mp hp).2 hq)).2.1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, htu] at hc
  exact hc

def tightDirs600 {d : ℕ} (F : G600 d) (k : ℕ) (u : V600 d) : Finset (Fin d) :=
  (dirs600 F u).filter fun i => (dirs600 F (flip600 u i)).card = k

/-- A vertex has at most twice the minimum degree many tight neighbors. -/
theorem tightNeighbors_card {d m : ℕ} {F : G600 d}
    (hs : sat600 (cube600 d) (subs600 d m) F) (u : V600 d) :
    (tightDirs600 F (m-1) u).card ≤ 2*(m-1) := by
  classical
  let A := tightDirs600 F (m-1) u
  let R := A.biUnion fun i => (dirs600 F (flip600 u i)).image (Prod.mk i)
  let RT := R.image Prod.swap
  have hcover : A ×ˢ A ⊆ R ∪ RT := by
    intro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    by_cases he : j ∈ dirs600 F (flip600 u i)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i,hi,Finset.mem_image.mpr ⟨j,he,rfl⟩⟩)
    · have hti : (dirs600 F (flip600 u i)).card = m-1 := (Finset.mem_filter.mp hi).2
      have hei := dirs600_flip_symm.mpr (Finset.mem_filter.mp hi).1
      have hr := (Finset.mem_filter.mp (tight_dirs_used hs hti he hei)).2.2
      rw [flip600_comm] at hr
      have hed := dirs600_flip_symm.mp hr
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(j,i), Finset.mem_biUnion.mpr
          ⟨j,hj,Finset.mem_image.mpr ⟨i,hed,rfl⟩⟩, rfl⟩)
  have hR : R.card ≤ A.card * (m-1) := by
    calc
      R.card ≤ ∑ i ∈ A, ((dirs600 F (flip600 u i)).image (Prod.mk i)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ A, (m-1) := by
        apply Finset.sum_le_sum
        intro i hi
        have he : (dirs600 F (flip600 u i)).card = m-1 := (Finset.mem_filter.mp hi).2
        exact Finset.card_image_le.trans_eq he
      _ = _ := by simp
  have hcard : A.card * A.card ≤ A.card * (2*(m-1)) := by
    calc
      A.card * A.card = (A ×ˢ A).card := (Finset.card_product _ _).symm
      _ ≤ (R ∪ RT).card := Finset.card_le_card hcover
      _ ≤ R.card + RT.card := Finset.card_union_le _ _
      _ ≤ (A.card * (m-1)) + (A.card * (m-1)) :=
        Nat.add_le_add hR (Finset.card_image_le.trans hR)
      _ = _ := by rw [← Nat.mul_add, two_mul]
  by_cases he : A.card = 0
  · change A.card ≤ _
    omega
  · exact Nat.le_of_mul_le_mul_left hcard (Nat.pos_of_ne_zero he)

theorem sum_dirs600 {d : ℕ} {F : G600 d} (hF : F ⊆ cube600 d) :
    ∑ u : V600 d, (dirs600 F u).card = 2 * F.card := by
  classical
  let I := (Finset.univ : Finset (V600 d)).sigma (dirs600 F)
  let J := F.sigma id
  have hIJ : I.card = J.card := by
    apply Finset.card_bij (fun x _ => (⟨{x.1,flip600 x.1 x.2},x.1⟩ : Σ e : Finset (V600 d), V600 d))
    · intro ⟨u,i⟩ hi
      exact Finset.mem_sigma.mpr ⟨dirs600_mem.mp (Finset.mem_sigma.mp hi).2, by simp⟩
    · intro ⟨u,i⟩ hi ⟨v,j⟩ hj h
      have huv : u = v := by
        exact eq_of_heq (Sigma.ext_iff.mp h).2
      subst v
      have he := (Sigma.ext_iff.mp h).1
      change ({u, flip600 u i} : Finset _) = {u, flip600 u j} at he
      have h' : flip600 u i = flip600 u j := by
        have hh : flip600 u i ∈ ({u, flip600 u j} : Finset (V600 d)) := by rw [← he]; simp
        rcases Finset.mem_insert.mp hh with hh | hh
        · exact (flip600_ne u i hh).elim
        · exact Finset.mem_singleton.mp hh
      rw [flip600_injective u h']
    · intro ⟨e,u⟩ hj
      obtain ⟨heF, hu⟩ := Finset.mem_sigma.mp hj
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (hF heF)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, rfl⟩ := (card_diff_eq_one_iff_flip600 x y).mp (Finset.mem_filter.mp hy).2
      change u ∈ ({x, flip600 x i} : Finset _) at hu
      change ({x, flip600 x i} : Finset _) ∈ F at heF
      rcases Finset.mem_insert.mp hu with h | h
      · subst u
        exact ⟨⟨x,i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, dirs600_mem.mpr heF⟩, rfl⟩
      · simp only [Finset.mem_singleton] at h
        subst u
        refine ⟨⟨flip600 x i,i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact dirs600_flip_symm.mpr (dirs600_mem.mpr heF)
        · simp only [flip600_involutive, Finset.pair_comm]
  rw [Finset.card_sigma] at hIJ
  apply hIJ.trans
  rw [Finset.card_sigma]
  have hcard (e : Finset (V600 d)) (he : e ∈ F) : e.card = 2 := by
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (hF he)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.card_pair (edge600_ne (hF he))
  change ∑ e ∈ F, e.card = _
  rw [Finset.sum_congr rfl hcard]
  simp [Nat.mul_comm]

/-- Count edges oriented from two specified sets in either direction. -/
theorem sum_dirs600_between {d : ℕ} {F : G600 d} (A B : Finset (V600 d)) :
    ∑ u ∈ A, ((dirs600 F u).filter fun i => flip600 u i ∈ B).card =
    ∑ u ∈ B, ((dirs600 F u).filter fun i => flip600 u i ∈ A).card := by
  classical
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  let flipIncidence (q : Σ _ : V600 d, Fin d) : Σ _ : V600 d, Fin d :=
    ⟨flip600 q.1 q.2,q.2⟩
  have hi (q : Σ _ : V600 d, Fin d) : flipIncidence (flipIncidence q) = q := by
    rcases q with ⟨u,i⟩
    simp [flipIncidence, flip600_involutive]
  have maps (S T : Finset (V600 d)) :
      Set.MapsTo flipIncidence
        ↑(S.sigma fun u => (dirs600 F u).filter fun i => flip600 u i ∈ T)
        ↑(T.sigma fun u => (dirs600 F u).filter fun i => flip600 u i ∈ S) := by
    intro ⟨u,i⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at h ⊢
    exact ⟨h.2.2, dirs600_flip_symm.mpr h.2.1, by simpa [flipIncidence, flip600_involutive] using h.1⟩
  exact Finset.card_nbij' flipIncidence flipIncidence (maps A B) (maps B A)
    (fun q _ => hi q) (fun q _ => hi q)

/-- Combine the degree and incidence inequalities without natural subtraction. -/
theorem finiteLower_of_degree_counts {N E H T m t : ℝ}
    (hm : 2 ≤ m) (ht : 0 ≤ t)
    (hdegree : (2*m-1)*(N-H)-T ≤ 2*E)
    (hhigh : H*(t+1) ≤ 2*E) (htight : T*(t+1) ≤ 4*E) :
    N*(2*m-1)*(t+1) ≤ 2*E*(t+2*m+2) := by
  have hd := mul_le_mul_of_nonneg_right hdegree (show 0 ≤ t+1 by linarith)
  have hh := mul_le_mul_of_nonneg_left hhigh (show 0 ≤ 2*m-1 by linarith)
  linarith

/-- The numerical estimate from the degree argument implies the frozen strict bound. -/
theorem strictImprovement_of_finiteLower
    (hLower : ∀ m t d : ℕ, 2 ≤ m → t*t + t < d → t + m ≤ d →
      ∀ F, sat600 (cube600 d) (subs600 d m) F →
        (2 : ℝ)^d * (2*(m : ℝ)-1) * ((t : ℝ)+1) ≤
          2 * (F.card : ℝ) * ((t : ℝ) + 2*(m : ℝ)+2)) :
    wishpool_target_prop := by
  intro m hm
  let t := 8*m*m
  refine ⟨1/4, by norm_num, max (t*t+t+1) (t+m), ?_⟩
  intro d hd F hF
  have h₁ : t*t + t < d := by have := le_max_left (t*t+t+1) (t+m); omega
  have h₂ : t + m ≤ d := le_trans (le_max_right _ _) hd
  have hb := hLower m t d hm h₁ h₂ F hF
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htR : (t : ℝ) = 8*(m : ℝ)*(m : ℝ) := by dsimp [t]; push_cast; rfl
  have hcoeff : 2*((m : ℝ)-1+1/4) * ((t : ℝ)+2*(m : ℝ)+2) ≤
      (2*(m : ℝ)-1)*((t : ℝ)+1) := by
    rw [htR]
    nlinarith
  have hden : 0 < (2 : ℝ) * ((t : ℝ) + 2*(m : ℝ)+2) := by positivity
  apply (le_of_mul_le_mul_right ?_ hden)
  calc
    (((m : ℝ)-1+1/4)*2^d) * (2*((t : ℝ)+2*(m : ℝ)+2)) =
        2^d * (2*((m : ℝ)-1+1/4)*((t : ℝ)+2*(m : ℝ)+2)) := by ring
    _ ≤ 2^d * ((2*(m : ℝ)-1)*((t : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ ≤ (F.card : ℝ) * (2*((t : ℝ)+2*(m : ℝ)+2)) := by
      convert hb using 1 <;> ring

theorem finiteLower600 (m t d : ℕ) (hm : 2 ≤ m) (hd : t*t+t < d) (hd' : t+m ≤ d)
    (F : G600 d) (hs : sat600 (cube600 d) (subs600 d m) F) :
    (2 : ℝ)^d * (2*(m : ℝ)-1) * ((t : ℝ)+1) ≤
      2 * (F.card : ℝ) * ((t : ℝ)+2*(m : ℝ)+2) := by
  classical
  let k := m - 1
  let deg (u : V600 d) := (dirs600 F u).card
  let L := (Finset.univ : Finset (V600 d)).filter fun u => deg u ≤ t
  let H := (Finset.univ : Finset (V600 d)).filter fun u => t < deg u
  let T := L.filter fun u => deg u = k
  have hk : 0 < k := by dsimp [k]; omega
  have hmin (u : V600 d) : k ≤ deg u := dirs600_min_degree hs (by omega) u
  have hH (u : V600 d) : u ∈ H ↔ t < deg u := by simp [H]
  have hL (u : V600 d) : u ∈ L ↔ deg u ≤ t := by simp [L]
  have hcomp : Finset.univ \ H = L := by
    ext u
    simp [hH, hL]
  have htot : (∑ u ∈ L, deg u) + (∑ u ∈ H, deg u) = 2*F.card := by
    rw [← hcomp, Finset.sum_sdiff (Finset.subset_univ _)]
    exact sum_dirs600 hs.1
  have hcount : L.card + H.card = 2^d := by
    rw [← hcomp, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp [V600]
  have hTsub : T ⊆ L := Finset.filter_subset _ _
  have hT (u : V600 d) : u ∈ T ↔ u ∈ L ∧ deg u = k := Finset.mem_filter
  have hLsum : m*L.card ≤ (∑ u ∈ L, deg u) + T.card := by
    have hl : m*(L \ T).card ≤ ∑ u ∈ L \ T, deg u := by
      calc
        m*(L \ T).card = ∑ _u ∈ L \ T, m := by simp [Nat.mul_comm]
        _ ≤ _ := ?_
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨hlu, hnu⟩ := Finset.mem_sdiff.mp hu
      have hn : deg u ≠ k := fun he => hnu ((hT u).mpr ⟨hlu,he⟩)
      have hmu := hmin u
      dsimp [k] at hn hmu
      omega
    have ht : k*T.card ≤ ∑ u ∈ T, deg u := by
      calc
        k*T.card = ∑ _u ∈ T, k := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun u _ => hmin u
    have hn := Finset.card_sdiff_add_card_eq_card hTsub
    have he := Finset.sum_sdiff (f := deg) hTsub
    have hkm : k+1 = m := by dsimp [k]; omega
    have hmul : (k+1)*L.card ≤ (∑ u ∈ L, deg u) + T.card := by
      rw [← hn, Nat.mul_add, Nat.add_mul k 1 T.card, one_mul]
      rw [hkm]
      omega
    rwa [hkm] at hmul
  have hOut (u : V600 d) :
      ((dirs600 F u).filter fun i => flip600 u i ∈ H) = highDirs600 F t u := by
    simp only [highDirs600, hH, deg]
  have hHsum : k*L.card ≤ ∑ u ∈ H, deg u := by
    calc
      k*L.card = ∑ _u ∈ L, k := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ L, ((dirs600 F u).filter fun i => flip600 u i ∈ H).card := by
        apply Finset.sum_le_sum
        intro u hu
        rw [hOut]
        exact heavyNeighbors600 hs hd u ((hL u).mp hu)
      _ = ∑ u ∈ H, ((dirs600 F u).filter fun i => flip600 u i ∈ L).card :=
        sum_dirs600_between L H
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
  have hHbound : H.card*(t+1) ≤ 2*F.card := by
    calc
      H.card*(t+1) = ∑ _u ∈ H, (t+1) := by simp
      _ ≤ ∑ u ∈ H, deg u := Finset.sum_le_sum fun u hu => (hH u).mp hu
      _ ≤ _ := by omega
  have hTH : T.card ≤ 2*H.card := by
    have hb : k*T.card ≤ (2*k)*H.card := by
      calc
        k*T.card = ∑ _u ∈ T, k := by simp [Nat.mul_comm]
        _ ≤ ∑ u ∈ T, ((dirs600 F u).filter fun i => flip600 u i ∈ H).card := by
          apply Finset.sum_le_sum
          intro u hu
          have he : ((dirs600 F u).filter fun i => flip600 u i ∈ H) = dirs600 F u := by
            apply Finset.filter_true_of_mem
            intro i hi
            apply (hH _).mpr
            have hh := tightNeighbor_degree hs ((hT _).mp hu).2 hi
            change d-k ≤ deg (flip600 u i) at hh
            dsimp [k] at hh
            omega
          rw [he]
          exact hmin u
        _ = ∑ u ∈ H, ((dirs600 F u).filter fun i => flip600 u i ∈ T).card :=
          sum_dirs600_between T H
        _ ≤ ∑ _u ∈ H, 2*k := by
          apply Finset.sum_le_sum
          intro u _
          refine (Finset.card_le_card ?_).trans (tightNeighbors_card hs u)
          intro i hi
          obtain ⟨hdir,hti⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hdir, ((hT _).mp hti).2⟩
        _ = _ := by simp [Nat.mul_comm]
    rw [Nat.mul_comm 2 k, Nat.mul_assoc] at hb
    exact Nat.le_of_mul_le_mul_left hb hk
  have hTbound : T.card*(t+1) ≤ 4*F.card := by
    calc
      T.card*(t+1) ≤ (2*H.card)*(t+1) := Nat.mul_le_mul_right _ hTH
      _ ≤ _ := by
        rw [Nat.mul_assoc]
        omega
  have hdegree : (m+k)*L.card ≤ 2*F.card + T.card := by
    rw [Nat.add_mul]
    omega
  have hkr : (k : ℝ) = (m : ℝ)-1 := by
    dsimp [k]
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hN : (L.card : ℝ) + H.card = (2 : ℝ)^d := by exact_mod_cast hcount
  have hdegR : ((m : ℝ)+(k : ℝ)) * L.card ≤ 2*(F.card : ℝ) + T.card := by
    exact_mod_cast hdegree
  refine finiteLower_of_degree_counts (H := (H.card : ℝ)) (T := (T.card : ℝ))
    (by exact_mod_cast hm) (by positivity) ?_ ?_ ?_
  · rw [hkr] at hdegR
    have he : (2 : ℝ)^d - H.card = L.card := by linarith
    rw [he]
    linarith
  · exact_mod_cast hHbound
  · exact_mod_cast hTbound

theorem wishpool_solution : wishpool_target_prop := strictImprovement_of_finiteLower finiteLower600
