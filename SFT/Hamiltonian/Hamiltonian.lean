import SFT.Hamiltonian.Positions
import SFT.Perturbation.JoinedBuildings

/-!
# The Hamiltonian, and `H H = 0`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2: the Hamiltonian of a closed manifold with a stable Hamiltonian structure is the generating series of the signed weights of the rigid curves, an element of the Weyl algebra of the
good periodic orbits, and `H H = 0`.

The input is a `RigidCount` which satisfies `BoundaryIdentity`.

* `Building.RigidCount.pieces`: the data of the generating series, for one decoration of each building; the curves with a bad end are omitted.
* **`Building.RigidCount.hamiltonian`**: `H = ∑_{[α]} (1/#Aut α) σ(α) (-1)^{b(N_α)} q^{N_α} p^{P_α} ħ^{g_α - 1} T^{A_α}`.
* **`Building.RigidCount.hamiltonian_indep`**: `H` does not depend on the decorations; `Building.RigidCount.contrib_congr`: isomorphic buildings give the same contribution.
* **`Building.RigidCount.boundary_pieces`**: the boundary identity for the buildings gives the boundary identity for the words.
* **`Building.RigidCount.hamiltonian_mul_self`**: `H H = 0`. `Building.RigidCount.D_D`: `[H, ·]` is a differential.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- The labels of a set which is given by a list. -/
theorem labels_eq_coe {S L : Type*} {A : Set S} {l : List S} (hl : l.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ A) (f : S → L) : labels A f = (l.map f : Multiset L) := by
  classical
  have hA : A.Finite := (List.finite_toSet l).subset fun x hx => (h x).2 hx
  rw [labels, dif_pos hA, ← Multiset.map_coe]
  refine congrArg _ ((Multiset.Nodup.ext hA.toFinset.nodup (Multiset.coe_nodup.2 hl)).2 fun x => ?_)
  rw [Finset.mem_val, Finite.mem_toFinset, Multiset.mem_coe, h]

/-- The Koszul sign depends only on the parities of the letters of the word. -/
theorem koszul_congr {L : Type*} {p q : L → Prop} {src dst : List L} (h : ∀ x ∈ src, p x ↔ q x) : Weyl.koszul p src dst = Weyl.koszul q src dst := by
  classical
  unfold Weyl.koszul
  congr 2
  refine List.filter_congr fun z _ => ?_
  simp only [h _ (List.get_mem src z.1), h _ (List.get_mem src z.2)]

namespace Building

/-! ## 1. Buildings with good ends -/

/-- All ends lie over good orbits. -/
def EndsGood {k : ℕ} {δ : OrbitsStar H → ℝ} (α : Building H k δ) : Prop := ∀ x, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∃ g : Good H, α.data.orbit x = some g.1

section

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α v u : Building H k δ} {bp : orbits H → Q}

theorem map_orbit_goodWord {L : List α.dom.S} (h : ∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) : L.map α.data.orbit = (goodWord α L).map fun g => some g.1 := by
  obtain ⟨g, hg⟩ := exists_enum α L h
  conv_lhs => rw [← hg.map]
  conv_rhs => rw [← List.map_get_finRange (goodWord α L)]
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun i _ => hg.orbit i

theorem parity_goodWord [T2Space Q] [CompactSpace Q] (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) {L : List α.dom.S} (h : ∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) : Weyl.parity (vars hN par) (goodWord α L) = Weyl.wpar (ptPar par α) L := by
  have h1 : Weyl.wpar (ptPar par α) L = ((L.map α.data.orbit).map (opar par)).sum := by rw [List.map_map]; rfl
  rw [h1, map_orbit_goodWord h, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  change (vars hN par).π g = par g.1
  by_cases h : par g.1 = 1
  · exact (if_pos h).trans h.symm
  · exact (if_neg h).trans ((show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ h).symm

theorem sumT_goodWord [T2Space Q] [CompactSpace Q] (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) {L : List α.dom.S} (h : ∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) :
    ((goodWord α L).map (vars hN par).T).sum = totalPeriod (L.map α.data.orbit : Multiset (OrbitsStar H)) := by
  rw [map_orbit_goodWord h, totalPeriod, Multiset.map_coe, Multiset.sum_coe, List.map_map]; rfl

variable [T2Space Q] [CompactSpace Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

/-! ## 2. The class of a joined building -/

theorem lowOrbits_eq (M : PMatching v u) (d' : Deco bp u) : M.lowOrbits = ((freeNeg M d').map u.data.orbit : Multiset (OrbitsStar H)) := by
  classical
  refine (labels_univ_comp (g := fun z : M.LowS => z.1.1) (fun z z' h => Subtype.ext (Subtype.ext h)) _).trans (labels_eq_coe (d'.nodupN.filter _) (fun x => ?_) _)
  rw [List.mem_filter, d'.memN, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨x, h1⟩, fun ⟨z, hz⟩ => h2 z (congrArg Subtype.val hz)⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.1.2, fun z' h => z.2 ⟨z', Subtype.ext h⟩⟩

theorem uppOrbits_eq (M : PMatching v u) (d : Deco bp v) : M.uppOrbits = ((freePos M d).map v.data.orbit : Multiset (OrbitsStar H)) := by
  classical
  refine (labels_univ_comp (g := fun z : M.UppS => z.1.1) (fun z z' h => Subtype.ext (Subtype.ext h)) _).trans (labels_eq_coe (d.nodupP.filter _) (fun x => ?_) _)
  rw [List.mem_filter, d.memP, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨x, h1⟩, fun hz => h2 ⟨_, hz⟩ rfl⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.1.2, fun z' h => z.2 (by rw [← show z'.1 = z.1 from Subtype.ext h]; exact z'.2)⟩

/-- **The class of a joined building** of connected curves without marked points: the genus, the free ends, the area. -/
theorem cls_join (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (mv : v.data.mark = ∅) (mu : u.data.mark = ∅) (M : PMatching v u) (hM : M.dom.Nonempty) (d : Deco bp v) (d' : Deco bp u) :
    (join hk hδ hδ' hv hu M).cls = (({v.cls.1.1.sum + u.cls.1.1.sum + Nat.card M.dom - 1}, 0, (((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)),
      ((d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H))), v.cls.2 + u.cls.2) := by
  have hi := inv_join hk hδ hδ' hv hu M
  have c := (isConn_join_iff (hk := hk) (hδ := hδ) hδ' hv hu cv cu M).2 hM
  have mk0 : ∀ {β : Building H k δ}, β.data.mark = ∅ → β.inv.1.2.2 = 0 := fun {β} h => by
    rw [← β.inv_cls]; change β.data.mark.ncard = 0; rw [h, ncard_empty]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
  · obtain ⟨g, hg⟩ := Multiset.card_eq_one.1 c
    have h := genus_join hk hδ hδ' hv hu M cv cu c
    rw [hg, Multiset.sum_singleton] at h
    exact hg.trans (congrArg _ h)
  · have h : (join hk hδ hδ' hv hu M).inv.1.2.2 = 0 := by rw [hi]; change v.inv.1.2.2 + u.inv.1.2.2 = 0; rw [mk0 mv, mk0 mu]
    rw [← Building.inv_cls] at h
    exact h
  · refine (congrArg (fun t => t.2.1) hi).trans ?_
    change v.inv.2.1 + M.lowOrbits = _
    rw [lowOrbits_eq M d', add_comm, ← Multiset.coe_add]
    exact congrArg _ (labels_eq_coe d.nodupN d.memN _)
  · refine (congrArg (fun t => t.2.2) hi).trans ?_
    change u.inv.2.2 + M.uppOrbits = _
    rw [uppOrbits_eq M d, ← Multiset.coe_add]
    exact congrArg (· + _) (labels_eq_coe d'.nodupP d'.memP _)
  · exact congrArg (fun t => t.1.1) hi

end

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

namespace RigidCount

variable (C : RigidCount δ par bp) (hN : H.IsNondegenerate)

/-! ## 3. The generating series -/

open Classical in
/-- **The contribution of a curve** `α` with the decoration `d`: `(1/#Aut α) σ(α, d) (-1)^{b(N)} q^N p^P ħ^{g-1} T^A`, and `0` if an end lies over a bad orbit. -/
def contrib (α : Building H 3 (δ.δ 0).δ) (d : Deco bp α) : Weyl.W (vars hN par) :=
  ((if EndsGood α then wt α * C.σ α d else 0) * Weyl.χ (Weyl.parity (vars hN par) (goodWord α d.N))) • Weyl.wordT (vars hN par) (goodWord α d.N) (goodWord α d.P) (α.cls.1.1.sum - 1) α.cls.2

open Classical in
/-- **The rigid curves as pieces of a generating series**, for one decoration of each building. -/
def pieces (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : Weyl.Pieces (vars hN par) (ClOne δ) where
  N x := goodWord x.1.out (dec _).N
  P x := goodWord x.1.out (dec _).P
  g x := x.1.out.cls.1.1.sum
  A x := x.1.out.cls.2
  c x := if EndsGood x.1.out then wt x.1.out * C.σ _ (dec x.1.out) else 0
  odd x hx := by
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
    rw [parity_goodWord hN par fun y hy => h1 y (Or.inl (((dec _).memP y).1 hy)), parity_goodWord hN par fun y hy => h1 y (Or.inr (((dec _).memN y).1 hy)), ← Weyl.wpar_append]
    exact C.odd _ _ (right_ne_zero_of_mul h2)
  bdd := ⟨0, fun x _ => ⟨by exact_mod_cast Multiset.sum_nonneg x.1.out.genera_nonneg, x.1.out.area_nonneg⟩⟩
  finite K := by
    refine ((C.finite K).preimage (f := fun x : ClOne δ => x.1) Subtype.val_injective.injOn).subset fun x hx => ?_
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h1
    refine ⟨⟨_, right_ne_zero_of_mul h4⟩, le_of_eq_of_le ?_ h2⟩
    rw [sumT_goodWord hN par fun y hy => h3 y (Or.inl (((dec _).memP y).1 hy)), ← labels_eq_coe (dec _).nodupP (dec _).memP]; rfl

theorem pieces_term (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (x : ClOne δ) : (C.pieces hN dec).term x = C.contrib hN x.1.out (dec _) := rfl

/-- **The Hamiltonian**: the generating series of the signed weights of the rigid curves. -/
def hamiltonian (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : Weyl.W (vars hN par) := (C.pieces hN dec).H

theorem hamiltonian_apply (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (m : Weyl.Mon (Good H)) : (C.hamiltonian hN dec).1 m = ∑ᶠ x : ClOne δ, (C.contrib hN x.1.out (dec _)).1 m := rfl

/-! ## 4. Independence of the choices -/

/-- **Another decoration of a building gives the same contribution.** -/
theorem contrib_indep (α : Building H 3 (δ.δ 0).δ) (d d' : Deco bp α) : C.contrib hN α d' = C.contrib hN α d := by
  classical
  by_cases hα : EndsGood α
  swap
  · rw [contrib, contrib]; simp only [if_neg hα, zero_mul, zero_smul]
  have gP : ∀ d : Deco bp α, ∀ x ∈ d.P, ∃ g : Good H, α.data.orbit x = some g.1 := fun d x hx => hα x (Or.inl ((d.memP x).1 hx))
  have gN : ∀ d : Deco bp α, ∀ x ∈ d.N, ∃ g : Good H, α.data.orbit x = some g.1 := fun d x hx => hα x (Or.inr ((d.memN x).1 hx))
  -- another order of the ends
  let d₁ : Deco bp α := { d' with ray := d.ray, ray_ne := d.ray_ne, lim := d.lim }
  have h1 : C.σ α d₁ = Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) * C.σ α d := C.renumber α d d₁ rfl
  -- other markers
  have h2 : C.σ α d' = C.σ α d₁ := by
    have hr : ∀ x : α.dom.S, ∃ j : ℕ, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∃ r : ℝ, 0 < r ∧ d'.ray x = r • α.dom.rot x (j / mult (α.data.orbit x)) (d.ray x) := fun x => by
      by_cases hx : x ∈ α.data.pos ∨ x ∈ α.data.neg
      · obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := x) (hx.imp Or.inl Or.inl)
        obtain ⟨j, r, hr, h⟩ := exists_rot_eq le_rfl (δ.δ 0).pos (δ.δ 0).lt hx hP (d.ray_ne x) (d'.ray_ne x) (d.lim x hx P hP) (d'.lim x hx P hP)
        exact ⟨j, fun _ => ⟨r, hr, by rw [hP]; exact h⟩⟩
      · exact ⟨0, fun h => (hx h).elim⟩
    choose j hj using hr
    have hf : (α.data.pos ∪ α.data.neg).Finite := α.isBuilding.finite_pos.union α.isBuilding.finite_neg
    let r : α.dom.S → E2 := fun x => if x ∈ hf.toFinset then α.dom.rot x (j x / mult (α.data.orbit x)) (d.ray x) else d.ray x
    have hrr : ∀ x, r x ≠ 0 ∧ (x ∈ α.data.pos ∨ x ∈ α.data.neg → ∀ o, α.data.orbit x = some o → α.dom.IsDirLimit α.data.u x (r x) (bp o)) := fun x => by
      by_cases hx : x ∈ hf.toFinset
      · have hx' := hf.mem_toFinset.1 hx
        obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := x) (Or.imp Or.inl Or.inl hx')
        have h := isDirLimit_rot le_rfl (δ.δ 0).pos (δ.δ 0).lt hx' hP (d.ray_ne x) (d.lim x hx' P hP) one_pos (j x)
        simp only [one_smul] at h
        have e : r x = α.dom.rot x (j x / P.1.k) (d.ray x) := by change (if _ then _ else _) = _; rw [if_pos hx, hP]; rfl
        rw [e]
        exact ⟨h.1, fun _ o ho => by obtain rfl := Option.some.inj (hP.symm.trans ho); exact h.2⟩
      · have e : r x = d.ray x := if_neg hx
        rw [e]; exact ⟨d.ray_ne x, d.lim x⟩
    let d₂ : Deco bp α := d₁.setRay r (fun x => (hrr x).1) fun x => (hrr x).2
    have h3 : C.σ α d₂ = (∏ x ∈ hf.toFinset, bsgn (α.data.orbit x) ^ j x) * C.σ α d₁ :=
      C.σ_rot d₁ hf.toFinset (fun x hx => hf.mem_toFinset.1 hx) j d₂ rfl rfl (fun x hx => if_neg hx) fun x hx => if_pos hx
    have h4 : C.σ α d' = C.σ α d₂ := C.σ_scale rfl rfl fun x hx => by
      obtain ⟨r', hr', h⟩ := hj x hx
      exact ⟨r', hr', h.trans (congrArg _ (if_pos (hf.mem_toFinset.2 hx)).symm)⟩
    rw [h4, h3, Finset.prod_eq_one fun x hx => ?_, one_mul]
    obtain ⟨g, hg⟩ := hα x (hf.mem_toFinset.1 hx)
    have h5 : bsgn (α.data.orbit x) = 1 := by rw [hg]; exact if_neg g.2
    rw [h5, one_pow]
  have pP : d.P.Perm d'.P := (List.perm_ext_iff_of_nodup d.nodupP d'.nodupP).2 fun x => (d.memP x).trans (d'.memP x).symm
  have pN : d.N.Perm d'.N := (List.perm_ext_iff_of_nodup d.nodupN d'.nodupN).2 fun x => (d.memN x).trans (d'.memN x).symm
  have hpar : Weyl.parity (vars hN par) (goodWord α d'.N) = Weyl.parity (vars hN par) (goodWord α d.N) := by
    rw [parity_goodWord hN par (gN d'), parity_goodWord hN par (gN d), Weyl.wpar_perm _ pN]
  -- the words
  have hw : Weyl.word (vars hN par) (goodWord α d.N) (goodWord α d.P) = Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) • Weyl.word (vars hN par) (goodWord α d'.N) (goodWord α d'.P) := by
    rcases isEmpty_or_nonempty (Good H) with he | ⟨⟨g₀⟩⟩
    · have e0 : ∀ L : List α.dom.S, (∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) → L = [] := fun L h => List.eq_nil_iff_forall_not_mem.2 fun x hx => he.elim (h x hx).choose
      rw [e0 _ (gN d), e0 _ (gN d'), e0 _ (gP d), e0 _ (gP d')]
      simp [Weyl.koszul]
    · let ℓ : α.dom.S → Good H := fun x => (toGood (α.data.orbit x)).getD g₀
      have hℓ : ∀ L : List α.dom.S, (∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) → goodWord α L = L.map ℓ := fun L h => by
        rw [goodWord, ← List.filterMap_eq_map]
        refine List.filterMap_congr fun x hx => ?_
        obtain ⟨g, hg⟩ := h x hx
        simp only [ℓ, comp_apply, toGood_eq_some.2 hg]; rfl
      rw [hℓ _ (gN d), hℓ _ (gN d'), hℓ _ (gP d), hℓ _ (gP d')]
      have hn : (d.P ++ d.N).Nodup := List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x hx y hy hxy => Set.disjoint_left.1 α.isBuilding.isShape.neg_pos ((d.memN y).1 hy) (hxy ▸ (d.memP x).1 hx)⟩
      rw [Weyl.word_perm (ℓ := ℓ) pN pP hn]
      have e : ∀ x ∈ d.P ++ d.N, ptPar par α x = par (ℓ x).1 := fun x hx => by
        obtain ⟨g, hg⟩ := (List.mem_append.1 hx).elim (gP d x) (gN d x)
        have h3 : ℓ x = g := congrArg (fun o => Option.getD o g₀) (toGood_eq_some.2 hg)
        rw [h3, ptPar, hg]; rfl
      rw [koszul_congr fun x hx => (show (vars hN par).odd (ℓ x) ↔ ptPar par α x = 1 by rw [e x hx]; rfl)]
  have hk1 : Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) * Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) = 1 := by
    rw [Weyl.koszul, ← mul_pow]; norm_num
  rw [contrib, contrib, if_pos hα, if_pos hα, hpar, h2, h1, Weyl.wordT, Weyl.wordT, hw, smul_mul_assoc, smul_smul]
  congr 1; ring

/-- The image of a decoration under an isomorphism. -/
def _root_.SFT.Building.Deco.map {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (d : Deco bp α) : Deco bp β where
  N := d.N.map f.φ.φ
  P := d.P.map f.φ.φ
  nodupN := d.nodupN.map f.φ.injective
  nodupP := d.nodupP.map f.φ.injective
  memN x := by
    obtain ⟨y, rfl⟩ : ∃ y, f.φ.φ y = x := ⟨_, f.φ.φ.apply_symm_apply x⟩
    rw [List.mem_map_of_injective f.φ.injective, d.memN, f.mem_neg]
  memP x := by
    obtain ⟨y, rfl⟩ : ∃ y, f.φ.φ y = x := ⟨_, f.φ.φ.apply_symm_apply x⟩
    rw [List.mem_map_of_injective f.φ.injective, d.memP, f.mem_pos]
  ray x := f.φ.D (f.φ.φ.symm x) (d.ray (f.φ.φ.symm x))
  ray_ne x := D_ne_zero f.φ _ (d.ray_ne _)
  lim x hx o ho := by
    obtain ⟨y, rfl⟩ : ∃ y, f.φ.φ y = x := ⟨_, f.φ.φ.apply_symm_apply x⟩
    rw [f.φ.φ.symm_apply_apply]
    rw [f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt] at ho
    exact f.isDirLimit_iff.2 (d.lim y (by rwa [f.mem_pos, f.mem_neg] at hx) o ho)

/-- **Isomorphic buildings give the same contribution**, with any decorations. -/
theorem contrib_congr {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (d : Deco bp α) (d' : Deco bp β) : C.contrib hN β d' = C.contrib hN α d := by
  classical
  rw [C.contrib_indep hN β (d.map f) d']
  have ho := f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hg : EndsGood β ↔ EndsGood α := by
    constructor
    · intro h x hx
      have := h (f.φ.φ x) (by rwa [f.mem_pos, f.mem_neg])
      rwa [ho] at this
    · intro h y hy
      obtain ⟨x, rfl⟩ : ∃ x, f.φ.φ x = y := ⟨_, f.φ.φ.apply_symm_apply y⟩
      rw [ho]
      exact h x (by rwa [f.mem_pos, f.mem_neg] at hy)
  have hw : ∀ L : List α.dom.S, goodWord β (L.map f.φ.φ) = goodWord α L := fun L => by
    rw [goodWord, List.filterMap_map]
    exact List.filterMap_congr fun x _ => congrArg toGood (ho x)
  have hσ : C.σ β (d.map f) = C.σ α d := C.iso f d (d.map f) rfl rfl fun x _ => ⟨1, one_pos, by
    rw [one_smul]; change f.φ.D (f.φ.φ.symm (f.φ.φ x)) (d.ray (f.φ.φ.symm (f.φ.φ x))) = _; rw [f.φ.φ.symm_apply_apply]⟩
  rw [contrib, contrib, hσ, ← wt_congr f, cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]
  simp only [hg]
  change _ • Weyl.wordT _ (goodWord β (d.N.map f.φ.φ)) (goodWord β (d.P.map f.φ.φ)) _ _ = _
  rw [hw, hw]
  congr 3
  exact congrArg _ (hw d.N)

/-- **The Hamiltonian does not depend on the decorations.** -/
theorem hamiltonian_indep (dec dec' : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : C.hamiltonian hN dec' = C.hamiltonian hN dec :=
  Weyl.W.ext fun m => by
    rw [hamiltonian_apply, hamiltonian_apply]
    exact finsum_congr fun x => by rw [C.contrib_indep hN _ (dec _) (dec' _)]

/-! ## 5. The boundary identity for words -/

section Pair

variable {v u : Building H 3 (δ.δ 0).δ} (dv : Deco bp v) (du : Deco bp u)

/-- The decoration of `u` which fits to `dv` and `M`: the markers of `du`, rotated at the matched ends. -/
def fitTo (M : PMatching v u) : Deco bp u :=
  fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt du ((angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm M).1 ((angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm M).2

theorem fits_fitTo (M : PMatching v u) : Fits M dv (fitTo dv du M) := by
  have h := fits_fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du ((angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm M).1 ((angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm M).2
  have h1 : mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du ((angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm M).1 ((angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm M).2 = M := (angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).apply_symm_apply M
  rw [h1] at h
  exact h

theorem fitTo_mk (b : PBij v u) (j : b.Rots) : fitTo dv du (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du b j) = fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt du b j := by
  have h : (angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du b j) = ⟨b, j⟩ := (angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du).symm_apply_apply ⟨b, j⟩
  rw [fitTo, h]

/-- The matching with the markers of `dv` and `du`. -/
def baseMatch (b : PBij v u) : PMatching v u := mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du b fun _ => ⟨0, one_le_mult _⟩

open Classical in
/-- **The sum over the angles in the contribution of a pair to the boundary identity.** -/
theorem sum_pair_angles (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (mv : v.data.mark = ∅) (mu : u.data.mark = ∅) (a : BClass H) :
    ∑ᶠ M ∈ {M : PMatching v u | M.dom.Nonempty ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = a},
      (wt v * wt u * (-1) * faceSign M dv (fitTo dv du M) par * C.σ _ (fitTo dv du M) * C.σ _ dv) • joinWord M dv (fitTo dv du M) (vars hN par) =
    ∑ᶠ b : PBij v u, if b.dom.Nonempty ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (baseMatch dv du b)).cls = a then
      (wt v * wt u * (-1) * faceSign (baseMatch dv du b) dv du par * ((∏ᶠ z : b.dom, if (∃ g : Good H, v.data.orbit z.1.1 = some g.1) then (mult (v.data.orbit z.1.1) : ℚ) else 0) * C.σ _ du) * C.σ _ dv) • joinWord (baseMatch dv du b) dv du (vars hN par) else 0 := by
  rw [finsum_mem_def, sum_angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du]
  refine finsum_congr fun b => ?_
  let _ := Fintype.ofFinite b.dom
  have hcls : b.dom.Nonempty → ∀ j : b.Rots, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du b j)).cls = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (baseMatch dv du b)).cls := fun h j =>
    (cls_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu cv cu mv mu _ h dv du).trans (cls_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu cv cu mv mu (baseMatch dv du b) h dv du).symm
  split_ifs with hb
  · have h1 : ∀ j : b.Rots, indicator {M : PMatching v u | M.dom.Nonempty ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = a}
        (fun M => (wt v * wt u * (-1) * faceSign M dv (fitTo dv du M) par * C.σ _ (fitTo dv du M) * C.σ _ dv) • joinWord M dv (fitTo dv du M) (vars hN par)) (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du b j) =
        (wt v * wt u * (-1) * faceSign (baseMatch dv du b) dv du par * C.σ _ (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt du b j) * C.σ _ dv) • joinWord (baseMatch dv du b) dv du (vars hN par) := fun j => by
      refine (indicator_of_mem ?_ _).trans ?_
      · exact ⟨hb.1, (hcls hb.1 j).trans hb.2⟩
      · rw [fitTo_mk]; rfl
    rw [finsum_congr h1, finprod_eq_prod_of_fintype, ← C.sum_angle du b, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum]
  · refine finsum_eq_zero_of_forall_eq_zero fun j => indicator_of_notMem (fun h => hb ⟨h.1, (hcls h.1 j).symm.trans h.2⟩) _

end Pair

/-- The class of `BClass H` which belongs to a monomial. -/
def clsOf (m : Weyl.Mon (Good H)) : BClass H :=
  (({m.h + 1}, 0, (Finsupp.toMultiset m.q).map fun g => some g.1, (Finsupp.toMultiset m.p).map fun g => some g.1), m.A)

theorem coe_eq_toMultiset {l : List (Good H)} {m : Good H →₀ ℕ} : ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = (Finsupp.toMultiset m).map (fun g => some g.1) ↔ Weyl.cnt l = m := by
  classical
  have h1 : ∀ l : List (Good H), Finsupp.toMultiset (Weyl.cnt l) = (l : Multiset (Good H)) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => rw [Weyl.cnt_cons, map_add, ih, Finsupp.toMultiset_single, one_smul, Multiset.singleton_add, Multiset.cons_coe]
  rw [← Multiset.map_coe, (Multiset.map_injective fun g g' h => Subtype.ext (Option.some.inj h)).eq_iff, ← h1]
  exact (Multiset.toFinsupp (α := Good H)).symm.injective.eq_iff

open Classical in
/-- **The contribution of a pair** to the boundary identity for the class of the monomial `m` is its contribution to the boundary identity for the words; it is `0` if an end of `v` or `u` lies over a bad orbit. -/
theorem sum_pair (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (x : ClOne δ × ClOne δ) (m : Weyl.Mon (Good H)) :
    ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | M.dom.Nonempty ∧ (joinOut x M).cls = clsOf m},
      (wt x.1.1.out * wt x.2.1.out * (-1) * faceSign M (dec _) (fitTo (dec _) (dec _) M) par * C.σ _ (fitTo (dec _) (dec _) M) * C.σ _ (dec x.1.1.out)) • joinWord M (dec _) (fitTo (dec _) (dec _) M) (vars hN par) = (C.pieces hN dec).bdSum m x := by
  obtain ⟨⟨z, hv⟩, ⟨w, hu⟩⟩ := x
  set v := z.out with hvd
  set u := w.out with hud
  set V := vars hN par with hV
  let S := C.pieces hN dec
  have cz : S.c ⟨z, hv⟩ = if EndsGood v then wt v * C.σ _ (dec v) else 0 := rfl
  have cw : S.c ⟨w, hu⟩ = if EndsGood u then wt u * C.σ _ (dec u) else 0 := rfl
  by_cases sv : C.σ v (dec v) = 0
  · have h1 : S.c ⟨z, hv⟩ = 0 := by rw [cz, sv, mul_zero, ite_self]
    refine Eq.trans (finsum_mem_eq_zero_of_forall_eq_zero fun M _ => ?_) (Finset.sum_eq_zero fun p _ => ?_).symm
    · change (_ * C.σ v (dec v)) • _ = _
      rw [sv, mul_zero, zero_smul]
    · change (S.c ⟨z, hv⟩ * _ * _ * _ * _) • _ = _
      rw [h1]; simp only [zero_mul, zero_smul]
  obtain ⟨-, mv, cv, -⟩ := C.rigid _ _ sv
  have key := fun cu mu => C.sum_pair_angles hN (dec v) (dec u) hv hu cv cu mv mu (clsOf m)
  by_cases su : C.σ u (dec u) = 0
  · have h1 : S.c ⟨w, hu⟩ = 0 := by rw [cw, su, mul_zero, ite_self]
    refine Eq.trans (finsum_mem_eq_zero_of_forall_eq_zero fun M _ => ?_) (Finset.sum_eq_zero fun p _ => ?_).symm
    · have h2 : C.σ u (fitTo (dec v) (dec u) M) = 0 := by
        let _ := Fintype.ofFinite ((angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt (dec v) (dec u)).symm M).1.dom
        rw [fitTo, C.σ_fitDeco, su, mul_zero]
      change (_ * C.σ u (fitTo (dec v) (dec u) M) * _) • _ = _
      rw [h2, mul_zero, zero_mul, zero_smul]
    · change (_ * S.c ⟨w, hu⟩ * _ * _ * _) • _ = _
      rw [h1]; simp only [mul_zero, zero_mul, zero_smul]
  obtain ⟨-, mu, cu, -⟩ := C.rigid _ _ su
  refine (key cu mu).trans ?_
  have hcls : ∀ b : PBij v u, b.dom.Nonempty → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (baseMatch (dec v) (dec u) b)).cls = _ := fun b h => cls_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu cv cu mv mu (baseMatch (dec v) (dec u) b) h (dec v) (dec u)
  by_cases hg : EndsGood v ∧ EndsGood u
  · -- all ends good
    obtain ⟨gv, gu⟩ := hg
    obtain ⟨gP, hP⟩ := exists_enum v (dec v).P fun y hy => gv y (Or.inl (((dec v).memP y).1 hy))
    obtain ⟨gN', hN'⟩ := exists_enum v (dec v).N fun y hy => gv y (Or.inr (((dec v).memN y).1 hy))
    obtain ⟨gP', hP'⟩ := exists_enum u (dec u).P fun y hy => gu y (Or.inl (((dec u).memP y).1 hy))
    obtain ⟨gN, hNu⟩ := exists_enum u (dec u).N fun y hy => gu y (Or.inr (((dec u).memN y).1 hy))
    obtain ⟨Ψ, hΨ⟩ := exists_posEquiv hP hNu
    rw [← finsum_comp_equiv Ψ, finsum_eq_sum_of_fintype, Weyl.Pieces.bdSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : IsPos gP gN p (baseMatch (dec v) (dec u) (Ψ p)) := ⟨(hΨ p).1, (hΨ p).2⟩
    obtain ⟨e, he⟩ : ∃ e : p.dom ≃ (Ψ p).dom, ∀ i, (e i).1.1 = gP i.1 := hp.exists_domEquiv hP
    have hdom : (Ψ p).dom.Nonempty ↔ p.dom.Nonempty := ⟨fun ⟨z, hz⟩ => ⟨_, (e.symm ⟨z, hz⟩).2⟩, fun ⟨i, hi⟩ => ⟨_, (e ⟨i, hi⟩).2⟩⟩
    have hcard : Nat.card (baseMatch (dec v) (dec u) (Ψ p)).dom = p.dom.card := (Nat.card_congr e).symm.trans (by simp)
    by_cases hn : p.dom.Nonempty
    swap
    · rw [if_neg fun h => hn (hdom.1 h.1), if_neg fun h => hn h.1]
    -- the class and the monomial
    have w1 : (freeNeg (baseMatch (dec v) (dec u) (Ψ p)) (dec u)).map u.data.orbit = p.restN.map fun g => some g.1 := by
      rw [hp.freeNeg_eq hP hNu, List.map_map, Weyl.PMatch.restN, List.map_map]
      exact List.map_congr_left fun j _ => hNu.orbit j
    have w2 : (freePos (baseMatch (dec v) (dec u) (Ψ p)) (dec v)).map v.data.orbit = p.restP.map fun g => some g.1 := by
      rw [hp.freePos_eq hP, List.map_map, Weyl.PMatch.restP, List.map_map]
      exact List.map_congr_left fun j _ => hP.orbit j
    have w3 : (dec v).N.map v.data.orbit = (goodWord v (dec v).N).map fun g => some g.1 := map_orbit_goodWord fun y hy => gv y (Or.inr (((dec v).memN y).1 hy))
    have w4 : (dec u).P.map u.data.orbit = (goodWord u (dec u).P).map fun g => some g.1 := map_orbit_goodWord fun y hy => gu y (Or.inl (((dec u).memP y).1 hy))
    have hiff : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (baseMatch (dec v) (dec u) (Ψ p))).cls = clsOf m ↔ S.joinMon ⟨z, hv⟩ ⟨w, hu⟩ p = m := by
      rw [hcls _ (hdom.2 hn), w1, w2, w3, w4, ← List.map_append, ← List.map_append, clsOf, hcard]
      simp only [Prod.mk.injEq, coe_eq_toMultiset, Multiset.singleton_inj, true_and]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine Weyl.Mon.ext h2 h3 ?_ h4
        change v.cls.1.1.sum + u.cls.1.1.sum + (p.dom.card : ℤ) - 2 = m.h
        omega
      · rintro rfl
        refine ⟨⟨?_, rfl, rfl⟩, rfl⟩
        change _ = v.cls.1.1.sum + u.cls.1.1.sum + (p.dom.card : ℤ) - 2 + 1
        omega
    by_cases hm : S.joinMon ⟨z, hv⟩ ⟨w, hu⟩ p = m
    swap
    · rw [if_neg fun h => hm (hiff.1 h.2), if_neg fun h => hm h.2]
    rw [if_pos ⟨hdom.2 hn, hiff.2 hm⟩, if_pos ⟨hn, hm⟩]
    -- the weight, the sign and the word
    have hprod : (∏ᶠ y : (Ψ p).dom, if (∃ g : Good H, v.data.orbit y.1.1 = some g.1) then (mult (v.data.orbit y.1.1) : ℚ) else 0) = ∏ i : p.dom, (V.κ ((goodWord v (dec v).P).get i.1) : ℚ) := by
      rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : v.data.orbit (e i).1.1 = some ((goodWord v (dec v).P).get i.1).1 := by rw [he i]; exact hP.orbit i.1
      rw [if_pos ⟨_, h1⟩, h1]; rfl
    rw [hprod, hp.faceSign_eq hP hNu hN par hN' hP', hp.joinWord_eq hP hNu rfl rfl]
    refine congrArg (· • _) ?_
    change _ = S.c ⟨z, hv⟩ * S.c ⟨w, hu⟩ * (-1) * p.ksign (goodWord v (dec v).N) (goodWord u (dec u).P) (vars hN par) * ∏ i : p.dom, (V.κ ((goodWord v (dec v).P).get i.1) : ℚ)
    rw [cz, cw, if_pos gv, if_pos gu]
    generalize (∏ i : p.dom, (V.κ ((goodWord v (dec v).P).get i.1) : ℚ)) = t
    ring
  · -- a bad end is matched
    have h0 : S.c ⟨z, hv⟩ = 0 ∨ S.c ⟨w, hu⟩ = 0 := by
      by_cases gv : EndsGood v
      · exact Or.inr (by rw [cw, if_neg fun gu => hg ⟨gv, gu⟩])
      · exact Or.inl (by rw [cz, if_neg gv])
    refine Eq.trans (finsum_eq_zero_of_forall_eq_zero fun b => ?_) (Finset.sum_eq_zero fun p _ => ?_).symm
    swap
    · change (S.c ⟨z, hv⟩ * S.c ⟨w, hu⟩ * _ * _ * _) • _ = _
      rcases h0 with h0 | h0 <;> rw [h0] <;> simp only [mul_zero, zero_mul, zero_smul]
    split_ifs with hb
    swap
    · rfl
    have h1 := (hcls b hb.1).symm.trans hb.2
    have hlow : ∀ o ∈ (freeNeg (baseMatch (dec v) (dec u) b) (dec u)).map u.data.orbit ++ (dec v).N.map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho => by
      have h2 := congrArg (fun a : BClass H => a.1.2.2.1) h1
      have h3 : o ∈ (Finsupp.toMultiset m.q).map (fun g : Good H => (some g.1 : OrbitsStar H)) := by
        rw [← show _ = (Finsupp.toMultiset m.q).map (fun g : Good H => (some g.1 : OrbitsStar H)) from h2]; exact Multiset.mem_coe.2 ho
      obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 h3; exact ⟨g, rfl⟩
    have hupp : ∀ o ∈ (dec u).P.map u.data.orbit ++ (freePos (baseMatch (dec v) (dec u) b) (dec v)).map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho => by
      have h2 := congrArg (fun a : BClass H => a.1.2.2.2) h1
      have h3 : o ∈ (Finsupp.toMultiset m.p).map (fun g : Good H => (some g.1 : OrbitsStar H)) := by
        rw [← show _ = (Finsupp.toMultiset m.p).map (fun g : Good H => (some g.1 : OrbitsStar H)) from h2]; exact Multiset.mem_coe.2 ho
      obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 h3; exact ⟨g, rfl⟩
    have hbad : ∃ y : b.dom, ¬ ∃ g : Good H, v.data.orbit y.1.1 = some g.1 := by
      by_contra hno
      push Not at hno
      refine hg ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases hy with hy | hy
        · by_cases h2 : ∃ y' : b.dom, y'.1.1 = y
          · obtain ⟨y', rfl⟩ := h2; exact hno y'
          · exact hupp _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨((dec v).memP y).2 hy, decide_eq_true fun y' h3 => h2 ⟨y', h3⟩⟩)))
        · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem (((dec v).memN y).2 hy)))
      · rcases hy with hy | hy
        · exact hupp _ (List.mem_append_left _ (List.mem_map_of_mem (((dec u).memP y).2 hy)))
        · by_cases h2 : ∃ y' : b.dom, (b.e y').1 = y
          · obtain ⟨y', rfl⟩ := h2; rw [← b.orbit y']; exact hno y'
          · exact hlow _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨((dec u).memN y).2 hy, decide_eq_true fun y' h3 => h2 ⟨y', h3⟩⟩)))
    obtain ⟨y, hy⟩ := hbad
    have hz : (∏ᶠ y : b.dom, if (∃ g : Good H, v.data.orbit y.1.1 = some g.1) then (mult (v.data.orbit y.1.1) : ℚ) else 0) = 0 := by
      let _ := Fintype.ofFinite b.dom
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_zero (Finset.mem_univ y) (if_neg hy)
    rw [hz]; simp only [zero_mul, mul_zero, zero_smul]

/-- **The boundary identity for the words.** -/
theorem boundary_pieces (hC : BoundaryIdentity hN C) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : (C.pieces hN dec).Boundary := fun m => by
  have h := hC (clsOf m) (Multiset.card_singleton _) (fun o ho => by obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 ho; exact ⟨g, rfl⟩) (fun o ho => by obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 ho; exact ⟨g, rfl⟩)
    (fun x _ => dec x.1.1.out) (fun x M => fitTo (dec _) (dec _) M) fun x M => fits_fitTo _ _ M
  exact (finsum_congr fun x => (C.sum_pair hN dec x m).symm).trans h

/-! ## 6. The theorem -/

/-- **`H H = 0`.** -/
theorem hamiltonian_mul_self (hC : BoundaryIdentity hN C) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : C.hamiltonian hN dec * C.hamiltonian hN dec = 0 := (C.pieces hN dec).H_mul_H (C.boundary_pieces hN hC dec)

/-- The Hamiltonian is odd. -/
theorem isOdd_hamiltonian (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : Weyl.W.IsOdd (C.hamiltonian hN dec) := (C.pieces hN dec).isOdd_H

/-- **`D = [H, ·]` is a differential.** -/
theorem D_D (hC : BoundaryIdentity hN C) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (f : Weyl.W (vars hN par)) : Weyl.W.D (C.hamiltonian hN dec) (Weyl.W.D (C.hamiltonian hN dec) f) = 0 := (C.pieces hN dec).D_D (C.boundary_pieces hN hC dec) f

end RigidCount

end Building

end SFT
