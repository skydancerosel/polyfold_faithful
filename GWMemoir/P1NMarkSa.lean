import GWMemoir.P1NMarkObj

/-!
# The glued surfaces `S_a` on the Riemann sphere, for any marking in the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, p. 13), Definition 2.12 (third condition), Definition 3.6 (10) and Proposition 3.12
(pp. 65–69).  The marked points of `S_a` are those of the nodal domain, which lie in the core
`S ∖ (D_x ∪ D_y)`; on the sphere model `Ψ_a : S_a → S²` of `GWMemoir.NodeSaSphere` they are their
images under `Ψ_a`.  Here the marking of the nodal domain is any injective `z` with values in
the core.

## What is formalized

* `p1nmSph w hw`: the Riemann sphere `(S², j)` with the marked points `w`, no nodes;
  `nodeSa_surf_setMarked`: it is `nodeSa_surf a` re-marked by `w` (`rfl`), and
  `p1NDomSa_eq_p1nmSph` (`rfl`).  `p1nmSph_not_unstable`: stable for `n ≥ 3`.
* **`p1nmSph_iso`**: an isomorphism `(S², w) → (S², w')` is a `j`-preserving diffeomorphism of
  `S²` sending `w i` to `w' i`, so `range w` onto `range w'`; **`p1nmSph_iso_eq_id`**: if `w` and
  `w'` both take the values `e₀, -e₂, e₂` at the same three labels, it is the identity and
  `w = w'` (`nodeSa_eq_id_of_fix`).
* `nodeSaMarkM a z hc i = Ψ_a(z i)` for a marking `z` in the core, and **`nodeSaSurfM a z`**,
  the sphere model of `S_a` with this marking; `nodeSa_surf_eq_nodeSaSurfM` (`z = markedTwo`),
  `p1NDomSa_eq_nodeSaSurfM`.  **`nodeSaSurfM_iso_eq_id`**: if `z` and `z'` both take the values
  `inl e₀, inl e₁, inr e₀` at the same three labels, every isomorphism
  `nodeSaSurfM a z → nodeSaSurfM a' z'` is the identity of `S²` and the markings agree.
* `p1NObjSphM`: the object `(S², w, u)` over `a ≠ 0` from `P1NRegSa`, `P1NAreaSa`;
  `p1NObjSa_eq_p1NObjSphM` (`rfl`).
* Witness: the five-point marking `p1nmFive e₁` lies in the core (`p1nmFive_core`), so
  `nodeSaSurfM a (p1nmFive e₁)` exists for `0 < |a| < 1/2` and the uniqueness applies to it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (glLength)

variable {n : ℕ}

/-! ## 1. The marked Riemann sphere -/

/-- **The Riemann sphere `(S², j)` with the marked points `w` and no nodes.** -/
def p1nmSph (w : Fin n → S2) (hw : Injective w) : NodalSurface n where
  S := S2
  j := jStd
  marked := ⟨w, hw⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

/-- `nodeSa_surf a` re-marked by `w` is the marked sphere. -/
theorem nodeSa_surf_setMarked {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (w : Fin n → S2)
    (hw : Injective w) (hwn : ∀ i, ∀ p ∈ (nodeSa_surf a ha0 ha).nodes, w i ∉ p) :
    (nodeSa_surf a ha0 ha).setMarked w hw hwn = p1nmSph w hw := rfl

theorem nodeSa_surf_eq_p1nmSph {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_surf a ha0 ha = p1nmSph (nodeSa_marked a) (nodeSa_marked_injective ha0 ha) := rfl

theorem p1NDomSa_eq_p1nmSph (s : Fin 3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    p1NDomSa s a ha0 ha = p1nmSph (nodeSa_marked a ∘ p1NLab s)
      ((nodeSa_marked_injective ha0 ha).comp (p1NLab s).injective) := rfl

/-- **The marked sphere is stable for `n ≥ 3`.** -/
theorem p1nmSph_not_unstable (w : Fin n → S2) (hw : Injective w) (h3 : 3 ≤ n)
    (x : (p1nmSph w hw).S) : ¬ (p1nmSph w hw).IsUnstableComponent x := by
  have hC : connectedComponent x = univ :=
    PreconnectedSpace.connectedComponent_eq_univ (X := S2) x
  have hsp : (p1nmSph w hw).special ∩ connectedComponent x = (range w : Set S2) := by
    rw [hC, inter_univ]
    ext y
    exact ⟨fun h => h.elim id fun ⟨_, hp, _⟩ => absurd hp (Set.notMem_empty _), Or.inl⟩
  have hn : ((p1nmSph w hw).special ∩ connectedComponent x).ncard = n := by
    rw [hsp]
    exact (ncard_range_of_injective hw).trans (by simp)
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · rw [h, ncard_empty] at hn; omega

variable {w w' : Fin n → S2} {hw : Injective w} {hw' : Injective w'}

/-- **An isomorphism of marked spheres is a `j`-preserving diffeomorphism of `S²` sending the
marked points to the marked points**, so their images onto each other. -/
theorem p1nmSph_iso (f : (p1nmSph w hw).Iso (p1nmSph w' hw')) :
    (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x).comp (jStdMap x) =
      (jStdMap (f.φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x)) ∧
      (∀ i, f.φ (w i) = w' i) ∧ f.φ '' range w = range w' := by
  refine ⟨f.holo, f.marked, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (f.marked i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨w i, ⟨i, rfl⟩, f.marked i⟩

/-- **The core labels**: `w` takes the values `e₀, -e₂, e₂` at the labels `i₀, i₁, i₂`. -/
def P1nmCore (w : Fin n → S2) (i₀ i₁ i₂ : Fin n) : Prop :=
  w i₀ = pt 0 ∧ w i₁ = -pt 2 ∧ w i₂ = pt 2

/-- **An isomorphism of marked spheres with the same three core labels is the identity**, and
the markings agree (`nodeSa_eq_id_of_fix`). -/
theorem p1nmSph_iso_eq_id (f : (p1nmSph w hw).Iso (p1nmSph w' hw')) {i₀ i₁ i₂ : Fin n}
    (h : P1nmCore w i₀ i₁ i₂) (h' : P1nmCore w' i₀ i₁ i₂) :
    (∀ x : S2, f.φ x = x) ∧ w = w' := by
  have hfx : ∀ {i : Fin n} {p : S2}, w i = p → w' i = p → f.φ p = p := by
    intro i p e e'
    have := f.marked i
    change f.φ (w i) = w' i at this
    rw [e, e'] at this
    exact this
  have hid : ∀ x : S2, f.φ x = x :=
    nodeSa_eq_id_of_fix (ψ := f.φ) (hfx h.1 h'.1) (hfx h.2.1 h'.2.1) (hfx h.2.2 h'.2.2) f.holo
  refine ⟨hid, funext fun i => ?_⟩
  have := f.marked i
  change f.φ (w i) = w' i at this
  exact (hid (w i)).symm.trans this

/-- Every automorphism of a marked sphere with three core labels is the identity. -/
theorem p1nmSph_iso_eq_refl {i₀ i₁ i₂ : Fin n} (h : P1nmCore w i₀ i₁ i₂)
    (f : (p1nmSph w hw).Iso (p1nmSph w hw)) : f = NodalSurface.Iso.refl _ :=
  NodalSurface.Iso.ext fun x => (p1nmSph_iso_eq_id f h h).1 x

/-- A marked sphere with three core labels is stable (Definition 1.3). -/
theorem p1nmSph_isStable {i₀ i₁ i₂ : Fin n} (h : P1nmCore w i₀ i₁ i₂) :
    (p1nmSph w hw).IsStable :=
  have : Subsingleton ((p1nmSph w hw).Iso (p1nmSph w hw)) :=
    ⟨fun f g => (p1nmSph_iso_eq_refl h f).trans (p1nmSph_iso_eq_refl h g).symm⟩
  Finite.of_subsingleton

/-! ## 2. The sphere model of `S_a` with a marking in the core -/

/-- The core `S ∖ (D_x ∪ D_y)` of the standard discs. -/
def P1nmInCore (x : S22) : Prop := x ∉ nodeU_stdDisks.Dx ∧ x ∉ nodeU_stdDisks.Dy

/-- **The marked points `Ψ_a(z i)`** on the sphere model of `S_a`, for a marking `z` of the
nodal domain in the core. -/
def nodeSaMarkM (a : ℂ) (z : Fin n → S22) (hc : ∀ i, P1nmInCore (z i)) : Fin n → S2 :=
  fun i => nodeSa_Psi a (Sum.inl ⟨z i, hc i⟩)

variable {a : ℂ} {z : Fin n → S22} {hc : ∀ i, P1nmInCore (z i)}

theorem nodeSaMarkM_injective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hz : Injective z) :
    Injective (nodeSaMarkM a z hc) := fun _ _ h =>
  hz (congrArg Subtype.val (Sum.inl_injective ((nodeSa_Psi_bijective ha0 ha).1 h)))

/-- The marking of `twoSpheres` lies in the core. -/
theorem p1nm_markedTwo_core (i : Fin 4) : P1nmInCore (markedTwo i) := nodeU_stdDisks.marked i

/-- `Ψ_a` of a point in the core which is a marked point of `twoSpheres`. -/
theorem nodeSaMarkM_of_eq (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {i : Fin n} {l : Fin 4}
    (h : z i = markedTwo l) : nodeSaMarkM a z hc i = nodeSa_marked a l := by
  have e : (Sum.inl ⟨z i, hc i⟩ : nodeU_Sa nodeU_stdDisks (glLength a)) =
      nodeU_markedSa nodeU_stdDisks (glLength a) l := congrArg Sum.inl (Subtype.ext h)
  change nodeSa_Psi a _ = _
  rw [e]
  exact nodeSa_Psi_marked ha0 ha l

theorem nodeSaMarkM_markedTwo (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSaMarkM a markedTwo p1nm_markedTwo_core = nodeSa_marked a :=
  funext fun _ => nodeSaMarkM_of_eq ha0 ha rfl

variable (a) in
/-- **The sphere model of `S_a` with the marking `Ψ_a ∘ z`**, `z` an injective marking of the
nodal domain in the core. -/
def nodeSaSurfM (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (z : Fin n → S22) (hz : Injective z)
    (hc : ∀ i, P1nmInCore (z i)) : NodalSurface n :=
  p1nmSph (nodeSaMarkM a z hc) (nodeSaMarkM_injective ha0 ha hz)

lemma nodeSaSurfM_eq_setMarked (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hz : Injective z) :
    nodeSaSurfM a ha0 ha z hz hc = (nodeSa_surf a ha0 ha).setMarked (nodeSaMarkM a z hc)
      (nodeSaMarkM_injective ha0 ha hz) (fun _ _ hp => absurd hp (notMem_empty _)) := rfl

lemma nodeSaSurfM_marked (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hz : Injective z) (i : Fin n) :
    (nodeSaSurfM a ha0 ha z hz hc).marked i = nodeSa_Psi a (Sum.inl ⟨z i, hc i⟩) := rfl

theorem p1nmSph_congr {v v' : Fin n → S2} (hv : Injective v) (h : v = v') :
    p1nmSph v hv = p1nmSph v' (h ▸ hv) := by
  subst h; rfl

/-- **`nodeSa_surf a` is the instance `z = markedTwo`.** -/
theorem nodeSa_surf_eq_nodeSaSurfM (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_surf a ha0 ha =
      nodeSaSurfM a ha0 ha markedTwo markedTwo_injective p1nm_markedTwo_core :=
  (p1nmSph_congr _ (nodeSaMarkM_markedTwo ha0 ha).symm)

/-- **The glued surface of the stratum `s` is the instance `z = markedTwo ∘ p1NLab s`.** -/
theorem p1NDomSa_eq_nodeSaSurfM (s : Fin 3) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    p1NDomSa s a ha0 ha = nodeSaSurfM a ha0 ha (markedTwo ∘ p1NLab s)
      (p1nmAdmLab s).inj (fun _ => p1nm_markedTwo_core _) :=
  p1nmSph_congr _ (funext fun _ => (nodeSaMarkM_of_eq ha0 ha rfl).symm)

/-- **The core labels on the nodal domain**: `z` takes the values `inl e₀, inl e₁, inr e₀`
(the points which `Ψ_a` sends to `e₀, -e₂, e₂`) at the labels `i₀, i₁, i₂`. -/
def P1nmCoreDom (z : Fin n → S22) (i₀ i₁ i₂ : Fin n) : Prop :=
  z i₀ = Sum.inl (pt 0) ∧ z i₁ = Sum.inl (pt 1) ∧ z i₂ = Sum.inr (pt 0)

theorem nodeSaMarkM_core (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {i₀ i₁ i₂ : Fin n}
    (h : P1nmCoreDom z i₀ i₁ i₂) : P1nmCore (nodeSaMarkM a z hc) i₀ i₁ i₂ :=
  ⟨nodeSaMarkM_of_eq (l := 0) ha0 ha h.1, nodeSaMarkM_of_eq (l := 1) ha0 ha h.2.1,
    nodeSaMarkM_of_eq (l := 2) ha0 ha h.2.2⟩

/-- **An isomorphism `nodeSaSurfM a z → nodeSaSurfM a' z'` is a `j`-preserving diffeomorphism
of `S²` sending `Ψ_a(z i)` to `Ψ_{a'}(z' i)`.** -/
theorem nodeSaSurfM_iso {a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} {hz : Injective z} {z' : Fin n → S22} {hz' : Injective z'}
    {hc' : ∀ i, P1nmInCore (z' i)}
    (f : (nodeSaSurfM a ha0 ha z hz hc).Iso (nodeSaSurfM a' ha0' ha' z' hz' hc')) :
    (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x).comp (jStdMap x) =
      (jStdMap (f.φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x)) ∧
      (∀ i, f.φ (nodeSaMarkM a z hc i) = nodeSaMarkM a' z' hc' i) ∧
      f.φ '' range (nodeSaMarkM a z hc) = range (nodeSaMarkM a' z' hc') :=
  p1nmSph_iso f

/-- **Uniqueness of isomorphisms of the sphere models** (Definition 2.12, third condition, for a
marking in the core): if `z` and `z'` take the values `inl e₀, inl e₁, inr e₀` at the same three
labels, every isomorphism `nodeSaSurfM a z → nodeSaSurfM a' z'` is the identity of `S²`, and
`Ψ_a ∘ z = Ψ_{a'} ∘ z'`. -/
theorem nodeSaSurfM_iso_eq_id {a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} {hz : Injective z} {z' : Fin n → S22} {hz' : Injective z'}
    {hc' : ∀ i, P1nmInCore (z' i)}
    (f : (nodeSaSurfM a ha0 ha z hz hc).Iso (nodeSaSurfM a' ha0' ha' z' hz' hc'))
    {i₀ i₁ i₂ : Fin n} (h : P1nmCoreDom z i₀ i₁ i₂) (h' : P1nmCoreDom z' i₀ i₁ i₂) :
    (∀ x : S2, f.φ x = x) ∧ nodeSaMarkM a z hc = nodeSaMarkM a' z' hc' :=
  p1nmSph_iso_eq_id f (nodeSaMarkM_core ha0 ha h) (nodeSaMarkM_core ha0' ha' h')

/-! ## 3. The objects over `a ≠ 0` -/

/-- **The object `(S², w, u)`** for `n ≥ 3` injective marked points, from the regularity and
area facts of the sphere model. -/
def p1NObjSphM {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ) (u : S2 → S2)
    (w : Fin n → S2) (hw : Injective w) (h3 : 3 ≤ n) (hr : P1NRegSa a ha0 ha u)
    (har : P1NAreaSa a ha0 ha u) : StableMap omS2 n 3 d where
  dom := p1nmSph w hw
  u := u
  continuous := hr.continuous
  nodal := fun p hp => absurd hp (Set.notMem_empty p)
  regular := fun x _ => hr.regular x
  matching := fun _ _ h => absurd h (Set.notMem_empty _)
  area_nonneg := har
  stable := fun x h => absurd h (p1nmSph_not_unstable w hw h3 x)

/-- **The object of the stratum `s` over `a ≠ 0` is the instance
`w = nodeSa_marked a ∘ p1NLab s`.** -/
theorem p1NObjSa_eq_p1NObjSphM (s : Fin 3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ)
    (u : S2 → S2) (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) :
    p1NObjSa s a ha0 ha d u hr har = p1NObjSphM ha0 ha d u (nodeSa_marked a ∘ p1NLab s)
      ((nodeSa_marked_injective ha0 ha).comp (p1NLab s).injective) (by norm_num) hr har := rfl

/-- The object over `a ≠ 0` on the sphere model `nodeSaSurfM a z`. -/
def p1NObjSaM {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ) (u : S2 → S2)
    (z : Fin n → S22) (hz : Injective z) (hc : ∀ i, P1nmInCore (z i)) (h3 : 3 ≤ n)
    (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) : StableMap omS2 n 3 d :=
  p1NObjSphM ha0 ha d u (nodeSaMarkM a z hc) (nodeSaMarkM_injective ha0 ha hz) h3 hr har

lemma p1NObjSaM_dom {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ) (u : S2 → S2)
    (z : Fin n → S22) (hz : Injective z) (hc : ∀ i, P1nmInCore (z i)) (h3 : 3 ≤ n)
    (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) :
    (p1NObjSaM ha0 ha d u z hz hc h3 hr har).dom = nodeSaSurfM a ha0 ha z hz hc := rfl

@[simp] lemma p1NObjSaM_u {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ) (u : S2 → S2)
    (z : Fin n → S22) (hz : Injective z) (hc : ∀ i, P1nmInCore (z i)) (h3 : 3 ≤ n)
    (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) :
    (p1NObjSaM ha0 ha d u z hz hc h3 hr har).u = u := rfl

/-! ## 4. The five-point marking in the core -/

/-- `inr (-e₂)` lies in the core. -/
theorem p1nm_inr_neg_pt2_core : P1nmInCore (Sum.inr (-pt 2)) := by
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨p, hp⟩)
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr hp
  · rintro (h | ⟨p, hp⟩)
    · exact (p1nm_neg_pt2_ne 2) (Sum.inr_injective h)
    · exact nodeSa_chi_symm_ne _ (Sum.inr_injective hp)

/-- **The five-point marking `p1nmFive e₁` lies in the core.** -/
theorem p1nmFive_core : ∀ i, P1nmInCore (p1nmFive (pt 1) i) := by
  intro i
  fin_cases i
  · exact p1nm_markedTwo_core 0
  · exact p1nm_markedTwo_core 1
  · exact p1nm_markedTwo_core 2
  · exact p1nm_inr_neg_pt2_core
  · exact p1nm_markedTwo_core 3

/-- The five-point marking has the core labels `0, 1, 2`. -/
theorem p1nmFive_coreDom (w : S2) : P1nmCoreDom (p1nmFive w) 0 1 2 := ⟨rfl, rfl, rfl⟩

/-- **The five-point sphere model of `S_a`**, `0 < |a| < 1/2`. -/
def p1nmFiveSa (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : NodalSurface 5 :=
  nodeSaSurfM a ha0 ha (p1nmFive (pt 1)) p1nmFive_adm_pt1.inj p1nmFive_core

/-- Every isomorphism between five-point sphere models is the identity of `S²`. -/
theorem p1nmFiveSa_iso_eq_id {a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} (f : (p1nmFiveSa ha0 ha).Iso (p1nmFiveSa ha0' ha')) (x : S2) :
    f.φ x = x :=
  (nodeSaSurfM_iso_eq_id f (p1nmFive_coreDom _) (p1nmFive_coreDom _)).1 x

/-- The five-point sphere model is stable. -/
theorem p1nmFiveSa_isStable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : (p1nmFiveSa ha0 ha).IsStable :=
  p1nmSph_isStable (nodeSaMarkM_core ha0 ha (p1nmFive_coreDom _))

end GWMemoir
