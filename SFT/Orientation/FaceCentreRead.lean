import SFT.Orientation.FaceCentre
import SFT.Orientation.TotGlueComm
import SFT.Orientation.UnitSum

/-!
# The reading of the orientations at a building without nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 6.2.1 and 6.6.2.

At the centre `x` of a chart without nodes the retraction has the derivative `1` and all forms satisfy the matching conditions. So the filler has nothing to add: `T_x` is the space of all variables, the fibre is the space of all forms, and the orientations of the linearized section at `x` are those of the operator `D(f̂ - s)(0)` on the
whole space.

* **`Orientation.glue_eq_sumRay_of_subsingleton`**: a sum with the operator `0 → 0` does not change the orientation.
* `FillData.ofFull`, **`FillData.glue_orn_full`**: the data of a filler with projections `1`; the orientation of the restriction is the given one.
* **`ChartPoint.Reads.toOrx_glue`**: the orientation of `DET (f, x)` read by composed isomorphisms.
* `RetractParam.tanFull`, `RetractParam.fibFull`, **`RetractParam.reads_full`**, **`RetractParam.toOrx_full`**: the reading on the whole spaces, and its comparison with the reading by data of the filler.
* **`ChartTriv.dr_centre`**, **`ChartTriv.dq_centre`**, **`ChartTriv.Dg_centre`**: the projections at `x` are the identity, and the derivative of the parametrization is `(0, k, v) ↦ (0, T k, v)`.
* **`ChartTriv.reads_centre`**, **`ChartTriv.toOrx_centre`**: the reading at `x` by the operator on the whole space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module Polyfold Polyfold.StrongRetr

noncomputable section

namespace SFT

namespace Orientation

/-! ## 1. The sum with the operator `0 → 0` -/

section Zero

variable {E F G H G₀ H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]

/-- The isomorphism of two spaces `0`. -/
def zeroEquiv (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton E] [Subsingleton F] : E ≃L[ℝ] F := ContinuousLinearEquiv.equivOfInverse 0 0 (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _

/-- `v ↦ (v, 0)`. -/
def inlEquiv (E G₀ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [Subsingleton G₀] : E ≃L[ℝ] (E × G₀) :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.inl ℝ E G₀) (ContinuousLinearMap.fst ℝ E G₀) (fun _ => rfl) fun _ => Prod.ext rfl (Subsingleton.elim _ _)

variable [Subsingleton G₀] [Subsingleton H₀] {T : FredholmOp E F} {S : FredholmOp G H} {S₀ : FredholmOp G₀ H₀}

/-- **The sum with `0 → 0` does not change the orientation**: the isomorphism `v ↦ (v, 0)` takes `o` to `o ⊕ (1 ⊗ 1*)`. If there were a sign, the associativity of the sums `T ⊕ 0 ⊕ 0` would give the same sign once and twice. -/
theorem glue_inlEquiv (h : Near (inlEquiv E G₀) (inlEquiv F H₀) T (prodOp T S₀)) (h₀ : IsIso S₀) (o : Or T) : glue h o = sumRay o (unitOr h₀) := by
  have h1 := sumRay_totGlueOr h h₀ o
  rcases eq_or_eq_sgn o (totGlueOr h h₀ o) with e | e
  · rw [← h1, e]
  exfalso
  rw [e, sumRay_sgn_left] at h1
  have n : Near (zeroEquiv G₀ (G₀ × G₀)) (zeroEquiv H₀ (H₀ × H₀)) S₀ (prodOp S₀ S₀) := near_of_eq fun _ => Subsingleton.elim _ _
  have k1 := h.sum (near_id S₀)
  have k2 := near_assoc T S₀ S₀
  have k3 := (near_id T).sum n
  have h2 := glue_sum h (near_id S₀) k1 o (unitOr h₀)
  rw [glue_id, ← h1, sumRay_sgn_left] at h2
  have h4 := glue_sum (near_id T) n k3 o (unitOr h₀)
  rw [glue_id, glue_unitOr_of_subsingleton n h₀ (h₀.sum h₀), ← sumRay_unitOr h₀ h₀] at h4
  have h5 := glue_glue k1 k2 (k1.trans k2) (sumRay o (unitOr h₀))
  rw [h2, glue_sgn, glue_assoc] at h5
  have h6 := glue_congr (k1.trans k2) k3 (fun v => Prod.ext rfl (Subsingleton.elim _ _)) (fun v => Prod.ext rfl (Subsingleton.elim _ _)) (sumRay o (unitOr h₀))
  exact sgn_one_ne _ (h5.trans (h6.trans h4))

/-- **The general form**: a total gluing map with second factor `0` is an isomorphism of the first factor. -/
theorem glue_eq_sumRay_of_subsingleton {a : E ≃L[ℝ] G} {g : F ≃L[ℝ] H} (n : Near a g T S) {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} (h : Near A Γ T (prodOp S S₀)) (hA : ∀ v, (A v).1 = a v) (hΓ : ∀ y, (Γ y).1 = g y) (h₀ : IsIso S₀) (o : Or T) :
    glue h o = sumRay (glue n o) (unitOr h₀) := by
  have k0 : Near (inlEquiv E G₀) (inlEquiv F H₀) T (prodOp T S₀) := near_of_eq fun _ => Prod.ext rfl (Subsingleton.elim _ _)
  have k1 := n.sum (near_id S₀)
  have h1 := glue_sum n (near_id S₀) k1 o (unitOr h₀)
  rw [glue_id, ← glue_inlEquiv k0 h₀ o, glue_glue k0 k1 (k0.trans k1)] at h1
  rw [← h1]
  exact glue_congr _ _ (fun v => Prod.ext (hA v) (Subsingleton.elim _ _)) (fun v => Prod.ext (hΓ v) (Subsingleton.elim _ _)) o

/-- The image of the identity is the whole space. -/
def topEq {P : E →L[ℝ] E} (hP : ∀ v, P v = v) : rangeS P ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (rangeS P).subtypeL (P.codRestrict (rangeS P) fun v => ⟨v, rfl⟩) (fun v => Subtype.ext (hP v)) hP

theorem topEq_apply {P : E →L[ℝ] E} (hP : ∀ v, P v = v) (v : rangeS P) : topEq hP v = v := rfl

theorem subsingleton_ker {P : E →L[ℝ] E} (hP : ∀ v, P v = v) : Subsingleton (LinearMap.ker (P : E →ₗ[ℝ] E)) := by
  have h1 : ∀ v : LinearMap.ker (P : E →ₗ[ℝ] E), (v : E) = 0 := fun v => (hP v).symm.trans v.2
  exact ⟨fun v w => Subtype.ext ((h1 v).trans (h1 w).symm)⟩

/-- **The data of a filler with projections `1`**, for every operator. -/
def FillData.ofFull (L : E →L[ℝ] F) {p : E →L[ℝ] E} {q : F →L[ℝ] F} (hp : ∀ v, p v = v) (hq : ∀ y, q y = y) : FillData L where
  p := p
  q := q
  idem_p v := hp _
  idem_q y := hq _
  maps v := hq _
  Φ := haveI := subsingleton_ker hp; haveI := subsingleton_ker hq; zeroEquiv _ _
  Φ_eq v := by
    haveI := subsingleton_ker hq
    rw [hq, sub_self]
    exact congrArg Subtype.val (Subsingleton.elim (α := LinearMap.ker (q : F →ₗ[ℝ] F)) _ 0)

namespace FillData

variable {L : E →L[ℝ] F} (d : FillData L) (hp : ∀ v, d.p v = v) (hq : ∀ y, d.q y = y) (hL : L.IsFredholm)

theorem near_full : Near (topEq hp).symm (topEq hq).symm (⟨L, hL⟩ : FredholmOp E F) (d.resOp hL) := near_of_eq fun v => Subtype.ext (by
  change L (d.p v) = d.q (L v)
  rw [hp, hq])

theorem near_full_symm : Near (topEq hp) (topEq hq) (d.resOp hL) (⟨L, hL⟩ : FredholmOp E F) := near_of_eq fun _ => rfl

/-- **With projections `1` the orientation of the restriction is the given one.** -/
theorem orn_full (o : Or (⟨L, hL⟩ : FredholmOp E F)) : d.orn hL o = glue (d.near_full hp hq hL) o := by
  haveI := subsingleton_ker hp
  haveI := subsingleton_ker hq
  refine totGlueOr_eq_of _ _ (glue_eq_sumRay_of_subsingleton (d.near_full hp hq hL) (near_of_eq (d.tot_intertwines hL)) (fun v => rfl) (fun y => ?_) d.isIso_isoOp o).symm
  rw [totG_fst, Subsingleton.elim (split d.q d.idem_q y).2 0, map_zero, sub_zero]
  rfl

theorem glue_orn_full (o : Or (⟨L, hL⟩ : FredholmOp E F)) : glue (d.near_full_symm hp hq hL) (d.orn hL o) = o := by
  rw [d.orn_full hp hq hL, glue_glue _ _ ((d.near_full hp hq hL).trans (d.near_full_symm hp hq hL))]
  exact (glue_congr _ (near_id _) (fun v => (topEq hp).apply_symm_apply v) (fun y => (topEq hq).apply_symm_apply y) o).trans (glue_id o _)

end FillData

end Zero

end Orientation

/-! ## 2. Readings on the whole spaces -/

section Abstract

open Polyfold Polyfold.StrongRetr SFT.Orientation

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {x : X} {p : ChartPoint B x} {f : X → Y} {hf : B.IsScFredholmSection f}

/-- **The orientation read by composed isomorphisms.** -/
theorem ChartPoint.Reads.toOrx_glue {X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    {a : ↥p.T ≃L[ℝ] X₁} {b : ↥p.K ≃L[ℝ] Y₁} {T : FredholmOp X₁ Y₁} {a' : ↥p.T ≃L[ℝ] X₂} {b' : ↥p.K ≃L[ℝ] Y₂} {S : FredholmOp X₂ Y₂} {c : X₁ ≃L[ℝ] X₂} {g : Y₁ ≃L[ℝ] Y₂} (h : Reads p hf a b T) (h' : Reads p hf a' b' S) (n : Orientation.Near c g T S)
    (ha : ∀ v, c (a v) = a' v) (hb : ∀ y, g (b y) = b' y) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (o : Orientation.Or T) : h'.toOrx hx hs (glue n o) = h.toOrx hx hs o := by
  obtain ⟨L, hL⟩ := p.linSet_nonempty hf hx hs
  obtain ⟨r, hr⟩ := (p.orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hx) hf hx).surjective (h.toOrx hx hs o)
  have h1 := (h.toOrx_eq_iff hx hs o r hL).1 hr.symm
  rw [← hr]
  refine (h'.toOrx_eq_iff hx hs _ r hL).2 ?_
  exact (Orientation.glue_congr (h' L hL) ((h L hL).trans n) (fun v => (ha v).symm) (fun y => (hb y).symm) (r ⟨L, hL⟩)).trans ((glue_glue (h L hL) n ((h L hL).trans n) (r ⟨L, hL⟩)).symm.trans (congrArg (glue n) h1))

namespace RetractParam

variable {G F' : ScBanach} {C : Set (G 0)} (M : RetractParam p G F' C) (hr : ∀ v, M.dr v = v) (hq : ∀ y, M.dq y = y)

/-- `T_zO ≅ G`, if the derivative of the retraction is `1`. -/
def tanFull : ↥p.T ≃L[ℝ] G 0 := M.tan.trans (topEq hr)

/-- `K_z ≅ F'`, if the projection of the fibres is `1`. -/
def fibFull : ↥p.K ≃L[ℝ] F' 0 := M.fibre.trans (topEq hq)

/-- The inverse of `tanFull` is the derivative of the parametrization. -/
theorem tanFull_symm_apply (v : G 0) : ((M.tanFull hr).symm v : p.c.φ.model.E 0) = M.Dg v := (M.Dg_dr v).symm ▸ rfl

theorem fibFull_apply (k : ↥p.K) : M.fibFull hq k = M.A (G.toBase 1 M.cen) k := rfl

variable {L : G 0 →L[ℝ] F' 0} (hL : L.IsFredholm) (d : FillData L) (hdp : d.p = M.dr) (hdq : d.q = M.dq)

theorem reads_full (h : Reads p hf (M.tan.trans (M.domEq d hdp)) (M.fibre.trans (M.codEq d hdq)) (d.resOp hL)) : Reads p hf (M.tanFull hr) (M.fibFull hq) (⟨L, hL⟩ : FredholmOp (G 0) (F' 0)) := fun K hK => by
  have h1 := (h K hK).trans (d.near_full_symm (fun v => by rw [hdp, hr]) (fun y => by rw [hdq, hq]) hL)
  have e1 : (M.tan.trans (M.domEq d hdp)).trans (topEq fun v => by rw [hdp, hr]) = M.tanFull hr := ContinuousLinearEquiv.ext (funext fun _ => rfl)
  have e2 : (M.fibre.trans (M.codEq d hdq)).trans (topEq fun y => by rw [hdq, hq]) = M.fibFull hq := ContinuousLinearEquiv.ext (funext fun _ => rfl)
  rw [e1, e2] at h1
  exact h1

/-- **The reading on the whole spaces** gives the same orientations as the one by the data of the filler. -/
theorem toOrx_full (h : Reads p hf (M.tan.trans (M.domEq d hdp)) (M.fibre.trans (M.codEq d hdq)) (d.resOp hL)) (h' : Reads p hf (M.tanFull hr) (M.fibFull hq) (⟨L, hL⟩ : FredholmOp (G 0) (F' 0))) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough)
    (o : Orientation.Or (⟨L, hL⟩ : FredholmOp (G 0) (F' 0))) : h.toOrx hx hs (d.orn hL o) = h'.toOrx hx hs o := by
  have h1 := ChartPoint.Reads.toOrx_glue h h' (d.near_full_symm (fun v => by rw [hdp, hr]) (fun y => by rw [hdq, hq]) hL) (fun _ => rfl) (fun _ => rfl) hx hs (d.orn hL o)
  rw [d.glue_orn_full] at h1
  exact h1.symm

end RetractParam

end Abstract

/-! ## 3. The centre of a chart -/

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)
open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hc : (T.pt x).1 = T.i.X.center) (hxs : x ∈ a.S.A.X.PObj.smoothSet)

include hc in
theorem centre_mem_N : (T.pt x).1 ∈ Fch.N := by rw [hc]; exact Fch.center_mem

variable (C) in
include hc in
/-- The parameter of the centre is `0` in the centred coordinates. -/
theorem centre_param : SFT.Filler.SecCoord.projK (C.inv (T.pt x).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 0 := by
  refine (congrArg SFT.Filler.SecCoord.projK ((congrArg C.inv hc).trans C.inv_cen)).trans ?_
  rw [map_zero]
  exact (add_zero _).symm

/-- **The data of the parametrization at the centre `x`.** -/
abbrev centreParam : RetractParam (T.centrePt T.mem hxs) (KSrc T.i.X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad T.i.X 𝒜 h) := (faceData Fch hV T.mem hxs (centre_mem_N Fch hc)).param

theorem centre_z : (faceData Fch hV T.mem hxs (centre_mem_N Fch hc)).z = 0 := faceData_z Fch hV T.mem hxs (centre_mem_N Fch hc) (centre_param C hc)

variable [IsEmpty (FloorNode T.i.X.B)]

/-- **The derivative of the retraction at the centre is the identity.** -/
theorem dr_centre (q : (KSrc T.i.X 𝒜 h) 0) : (centreParam Fch hV hc hxs).dr q = q := by
  have h1 : (centreParam Fch hV hc hxs).dr = scDeriv (E := KSrc T.i.X 𝒜 h) (F := KSrc T.i.X 𝒜 h) Fch.rc.U Fch.rc (faceData Fch hV T.mem hxs (centre_mem_N Fch hc)).z := rfl
  rw [h1, centre_z Fch hV hc hxs]
  exact Fch.scDeriv_rc q

/-- **The fibre at the centre is the space of all forms.** -/
theorem dq_centre (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : (centreParam Fch hV hc hxs).dq η = η := by
  refine ((faceData Fch hV T.mem hxs (centre_mem_N Fch hc)).mem_fib η).2 (Fch.fib_of_r_zero _ ?_ η)
  change (SFT.Filler.SecCoord.projK (C.inv (T.pt x).1)).1.1 = 0
  rw [centre_param C hc, map_zero, add_zero]
  exact kcen_r

/-- **The derivative of the parametrization at the centre** in the directions with `ṙ = 0`. -/
theorem Dg_centre {q : (KSrc T.i.X 𝒜 h) 0} (hq : q.1.1 = 0) : (centreParam Fch hV hc hxs).Dg q = C.tanB q := by
  have h1 : (centreParam Fch hV hc hxs).Dg = scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) Fch.rc.U (fun u => C.fwd (inclK (kcen T.i.X 𝒜 h + Fch.rc u))) (faceData Fch hV T.mem hxs (centre_mem_N Fch hc)).z := rfl
  have h2 : (fun u => C.fwd (inclK (kcen T.i.X 𝒜 h + Fch.rc u))) = fun u => C.fwd (inclK (Fch.r (kcen T.i.X 𝒜 h + u))) := funext fun u => congrArg (fun q => C.fwd (inclK q)) (add_sub_cancel _ _)
  rw [h1, h2, centre_z Fch hV hc hxs]
  exact Fch.scDeriv_fwd hq

/-- The derivative of the parametrization at the centre keeps `ṙ`. -/
theorem Dg_centre_r (q : (KSrc T.i.X 𝒜 h) 0) : (show T.i.X.Sp 0 from (centreParam Fch hV hc hxs).Dg q).1.1 = q.1.1 := by
  have h1 : (centreParam Fch hV hc hxs).Dg = scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) Fch.rc.U (fun u => C.fwd (inclK (kcen T.i.X 𝒜 h + Fch.rc u))) (faceData Fch hV T.mem hxs (centre_mem_N Fch hc)).z := rfl
  have h2 : (fun u => C.fwd (inclK (kcen T.i.X 𝒜 h + Fch.rc u))) = fun u => C.fwd (inclK (Fch.r (kcen T.i.X 𝒜 h + u))) := funext fun u => congrArg (fun q => C.fwd (inclK q)) (add_sub_cancel _ _)
  rw [h1, h2, centre_z Fch hV hc hxs]
  exact Fch.scDeriv_fwd_r q

/-- **`T_x ≅ {(ṙ, k, v)}`**, the inverse of the derivative of the parametrization. -/
def tanX : ↥(T.centrePt T.mem hxs).T ≃L[ℝ] (KSrc T.i.X 𝒜 h) 0 := (centreParam Fch hV hc hxs).tanFull (dr_centre Fch hV hc hxs)

/-- **The fibre at `x` is the space of all forms**, by the map `A` of the change of the fibres. -/
def fibX : ↥(T.centrePt T.mem hxs).K ≃L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := (centreParam Fch hV hc hxs).fibFull (dq_centre Fch hV hc hxs)

theorem tanX_symm_apply {q : (KSrc T.i.X 𝒜 h) 0} (hq : q.1.1 = 0) : (show T.i.X.Sp 0 from (((tanX Fch hV hc hxs).symm q : ↥(T.centrePt T.mem hxs).T) : (T.centrePt T.mem hxs).c.φ.model.E 0)) = C.tanB q := ((centreParam Fch hV hc hxs).tanFull_symm_apply _ q).trans (Dg_centre Fch hV hc hxs hq)

theorem tanX_symm_r (q : (KSrc T.i.X 𝒜 h) 0) : (show T.i.X.Sp 0 from (((tanX Fch hV hc hxs).symm q : ↥(T.centrePt T.mem hxs).T) : (T.centrePt T.mem hxs).c.φ.model.E 0)).1.1 = q.1.1 :=
  (congrArg (fun w : T.i.X.Sp 0 => w.1.1) ((centreParam Fch hV hc hxs).tanFull_symm_apply _ q)).trans (Dg_centre_r Fch hV hc hxs q)

/-- The first coordinate of `tanX`: the derivative of the gluing parameters. -/
theorem tanX_r (w : ↥(T.centrePt T.mem hxs).T) : (tanX Fch hV hc hxs w).1.1 = (show T.i.X.Sp 0 from (w : (T.centrePt T.mem hxs).c.φ.model.E 0)).1.1 := by
  have h1 := tanX_symm_r Fch hV hc hxs (tanX Fch hV hc hxs w)
  have h2 : (tanX Fch hV hc hxs).symm (tanX Fch hV hc hxs w) = w := (tanX Fch hV hc hxs).symm_apply_apply w
  exact h1.symm.trans (congrArg (fun w' : ↥(T.centrePt T.mem hxs).T => (show T.i.X.Sp 0 from (w' : (T.centrePt T.mem hxs).c.φ.model.E 0)).1.1) h2)

section Read

variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W) (hA : (dShift f Fch.r Fch.𝓜 0).IsFredholm)

include ha hf hW in
/-- **The operator `D(f̂ - s)(0)` on the whole space is a reading of `Lin (∂̄_J̃, x)`.** -/
theorem reads_centre : Reads (T.centrePt T.mem hxs) hF.2 (tanX Fch hV hc hxs) (fibX Fch hV hc hxs) (⟨dShift f Fch.r Fch.𝓜 0, hA⟩ : FredholmOp _ _) :=
  (centreParam Fch hV hc hxs).reads_full (dr_centre Fch hV hc hxs) (dq_centre Fch hV hc hxs) hA (FillData.ofFull _ (dr_centre Fch hV hc hxs) (dq_centre Fch hV hc hxs)) rfl rfl
    (faceReads_dShift Fch hV T.mem hxs (centre_mem_N Fch hc) (centre_param C hc) ha hF hf hW hA _ rfl rfl)

/-- **The comparison with the reading by the data of the filler**, which is used along the paths from the centre. -/
theorem toOrx_centre (d : FillData (dShift f Fch.r Fch.𝓜 0)) (hp : d.p = (centreParam Fch hV hc hxs).dr) (hq : d.q = (centreParam Fch hV hc hxs).dq) (hR : FaceReads Fch hV T.mem hxs (centre_mem_N Fch hc) hF hA d hp hq) (hsec : a.S.A.B.HasScPlusSectionsThrough)
    (o : Orientation.Or (⟨dShift f Fch.r Fch.𝓜 0, hA⟩ : FredholmOp _ _)) : Reads.toOrx hR hxs hsec (d.orn hA o) = (reads_centre Fch hV hc hxs ha hF hf hW hA).toOrx hxs hsec o :=
  (centreParam Fch hV hc hxs).toOrx_full (dr_centre Fch hV hc hxs) (dq_centre Fch hV hc hxs) hA d hp hq hR (reads_centre Fch hV hc hxs ha hF hf hW hA) hxs hsec o

end Read

end ChartTriv

end SFT
