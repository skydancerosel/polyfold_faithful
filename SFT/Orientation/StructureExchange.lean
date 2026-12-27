import SFT.Orientation.StructureShift

/-!
# The exchange at the punctures for two complex structures of the surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientations are continuous in the complex structure); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

In the situation `Shifted` the operators for `κ` are carried to the sections and forms for `j`, where the cut-off maps at the punctures are those for `j`.

* `SpliceCpt.pull`: an exchange, carried to isomorphic spaces.
* `Shifted.op`, `Shifted.ev_op`: the operator for `κ` on the sections and forms for `j`, and its values.
* `Shifted.ex`: these operators, for all choices of loops at the punctures, as an `EndExchange`; `Shifted.start`: the orientations from which one starts.
* **`Shifted.glued_of_isSurfOr`**: the orientation for `κ` which is obtained from the ends and the complex orientation is, on the spaces for `j`, the one of the system `ex`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle

section Abstract

variable {E F G H P O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup O] [NormedSpace ℝ O] [CompleteSpace O]

/-- **An exchange, carried to isomorphic spaces.** -/
theorem SpliceCpt.pull {R : Fredholm.Splice E P E P} {R' : Fredholm.Splice F O F O} {R₁ : Fredholm.Splice G P G P} {R₁' : Fredholm.Splice H O H O} {T₁ T₃ : FredholmOp G H} {U Z : FredholmOp P O} (h : SpliceCpt R₁ R₁' T₁ U T₃ Z) (S : E ≃L[ℝ] G) (Q : F ≃L[ℝ] H)
    (hc : ∀ v, S (R.c₁₃ v) = R₁.c₁₃ (S v)) (he : ∀ u, S (R.s₂₃ u) = R₁.s₂₃ u) (hr : ∀ v, R.s₁₀ v = R₁.s₁₀ (S v)) (hk : ∀ u, R.c₂₀ u = R₁.c₂₀ u)
    (hc' : ∀ v, Q (R'.c₁₃ v) = R₁'.c₁₃ (Q v)) (he' : ∀ u, Q (R'.s₂₃ u) = R₁'.s₂₃ u) (hr' : ∀ v, R'.s₁₀ v = R₁'.s₁₀ (Q v)) (hk' : ∀ u, R'.c₂₀ u = R₁'.c₂₀ u) :
    SpliceCpt R R' (conjOp S.symm Q.symm T₁) U (conjOp S.symm Q.symm T₃) Z := by
  have q1 : ∀ z, R'.c₁₃ (Q.symm z) = Q.symm (R₁'.c₁₃ z) := fun z => Q.injective (by rw [hc', Q.apply_symm_apply, Q.apply_symm_apply])
  have q2 : ∀ u, R'.s₂₃ u = Q.symm (R₁'.s₂₃ u) := fun u => Q.injective (by rw [he', Q.apply_symm_apply])
  constructor
  · refine (congrArg IsCompactOperator (funext fun v => ?_)).mp ((h.k₁₃.comp_clm (S : E →L[ℝ] G)).clm_comp (Q.symm : H →L[ℝ] F))
    change Q.symm (T₃.1 (R₁.c₁₃ (S v)) - R₁'.c₁₃ (T₁.1 (S v))) = Q.symm (T₃.1 (S (R.c₁₃ v))) - R'.c₁₃ (Q.symm (T₁.1 (S v)))
    rw [hc, q1, map_sub]
  · refine (congrArg IsCompactOperator (funext fun v => ?_)).mp (h.k₂₃.clm_comp (Q.symm : H →L[ℝ] F))
    change Q.symm (T₃.1 (R₁.s₂₃ v) - R₁'.s₂₃ (U.1 v)) = Q.symm (T₃.1 (S (R.s₂₃ v))) - R'.s₂₃ (U.1 v)
    rw [he, q2, map_sub]
  · refine (congrArg IsCompactOperator (funext fun v => ?_)).mp (h.k₁₀.comp_clm (S : E →L[ℝ] G))
    change Z.1 (R₁.s₁₀ (S v)) - R₁'.s₁₀ (T₁.1 (S v)) = Z.1 (R.s₁₀ v) - R'.s₁₀ (Q.symm (T₁.1 (S v)))
    rw [hr, hr', Q.apply_symm_apply]
  · refine (congrArg IsCompactOperator (funext fun v => ?_)).mp h.k₂₀
    change Z.1 (R₁.c₂₀ v) - R₁'.c₂₀ (U.1 v) = Z.1 (R.c₂₀ v) - R'.c₂₀ (U.1 v)
    rw [hk, hk']

end Abstract

namespace Shifted

variable {X : NodedSurface} {W : EndSystem X} {κ : AlmostComplexStructure E2 X.S} {N : Set X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {B' : (W.withJ κ).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : (X.withJ κ).S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ}
  (a : Shifted κ N B B' A A') {hB : B.IsMatched} (hB' : B'.IsMatched) {hℓ : 2 ≤ ℓ} {𝓕 : B.PunctureFrames A} [DecidableEq W.Γ] [Fintype W.Γ]

attribute [local instance] dec fin

omit [DecidableEq W.Γ] [Fintype W.Γ] in
include a in
lemma sec_ext {v w : (sec hB' ℓ hℓ) m} (h : ∀ y : X.S, sev hB' hℓ m y v = sev hB' hℓ m y w) : v = w := sev_inj hB' h

variable (hB hℓ) in
/-- **The operator for `κ`, on the sections and forms for `j`.** -/
def op (hA' : B'.IsZeroOrder A') (hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame B' A' U) : FredholmOp ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) :=
  conjOp (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm (a.formI hℓ m).symm (crF m hB' hℓ hA' hE')

variable {hB'} in
omit [DecidableEq W.Γ] [Fintype W.Γ] in
lemma formI_op {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame B' A' U} (v) :
    a.formI hℓ m ((a.op hB hB' hℓ hA' hE').1 v) = (crF m hB' hℓ hA' hE').1 (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v) := by
  change a.formI hℓ m ((a.formI hℓ m).symm ((crF m hB' hℓ hA' hE').1 ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm.symm v))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]; rfl

variable {hB'} in
omit [DecidableEq W.Γ] [Fintype W.Γ] in
/-- **Its values**: `½ (P ∇h χ⁻¹ + K ∇h κ χ⁻¹) + A h`. -/
theorem ev_op {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame B' A' U} (v) {y : X.S} (hy : y ∉ W.pts) (w : E2) :
    B.ev hℓ m y ((a.op hB hB' hℓ hA' hE').1 v) w = (1 / 2 : ℝ) • (B.P y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j κ y w)) +
      B.K y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y (κ.J y (shiftInv X.j κ y w)))) + A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) w := by
  have h2 : shiftJ X.j κ y (shiftInv X.j κ y w) = w := DFunLike.congr_fun (shiftJ_comp_shiftInv (a.inj y)) w
  have h1 := a.formI_apply hℓ ((a.op hB hB' hℓ hA' hE').1 v) y (shiftInv X.j κ y w)
  rw [h2, formI_op] at h1
  have h3 : (fun z : X.S => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v)) = fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v := funext fun z => a.secI_apply hB hB' _ v z
  have h4 := congrArg (fun L : E2 →L[ℝ] F => L (shiftInv X.j κ y w)) (crF_apply (m := m) (hB := hB') (hℓ := hℓ) hA' hE' (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v) y)
  refine h1.symm.trans (h4.trans ?_)
  have h5 : ∀ g : X.S → F, B'.cr A' g y (shiftInv X.j κ y w) = (1 / 2 : ℝ) • (B.P y (X.d g y (shiftInv X.j κ y w)) + B.K y (X.d g y (κ.J y (shiftInv X.j κ y w)))) + A y (g y) w := fun g => by
    have k1 := congrArg (fun L : E2 →L[ℝ] F => L (shiftInv X.j κ y w)) (B'.cr_off A' g hy)
    refine k1.trans ?_
    have k2 := B'.dbar_apply g hy (shiftInv X.j κ y w)
    refine (congrArg₂ (· + ·) k2 (a.A y hy (g y) (shiftInv X.j κ y w))).trans ?_
    rw [h2, a.P y hy, a.K y hy]; rfl
  exact (congrArg (fun g : X.S → F => B'.cr A' g y (shiftInv X.j κ y w)) h3).trans (h5 _)

variable {𝒞 : Cuts 𝓕 hB hℓ m} (h : ∀ x, tsupport (𝒞.χ x).χ ⊆ N ∧ tsupport (𝒞.C x).χ.χ ⊆ N) (hA' : B'.IsZeroOrder A') (hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame B' A' U)

/-- **The operators for `κ` with the loops `S_x`, `x ∈ s`, on the sections and forms for `j`**, as an `EndExchange`. The cut-off maps are those for `j`. -/
def ex : EndExchange W.Γ ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) (fun x => Mdl.Sp (𝓕.V x) (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le) fun x => Mdl.Sp (𝓕.V x) (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le where
  T s := (a.term hB' 𝒞 h s).op hB hB' hℓ (Cuts.isZeroOrder (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' s) (Cuts.hasFrame (W := W.withJ κ) (a.cuts hB' 𝒞 h) hE' s)
  U x := capF (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (ℓ + m)
  Z x := capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x)) (ℓ + m)
  A x := (𝒞.M x).spliceS
  A' x := (𝒞.M x).spliceF
  cpt s s' x hx e := by
    have k := (surfEx (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' hE').cpt s s' x hx e
    refine SpliceCpt.pull k (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (a.formI hℓ m) (fun v => ?_) (fun _ => rfl) (fun v => ?_) (fun _ => rfl) (fun v => ?_) (fun _ => rfl) (fun v => ?_) fun _ => rfl
    · exact congrArg (fun z => a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m ((𝒞.M x).cS z)) ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm_apply_apply v).symm
    · exact congrArg (𝒞.M x).rS ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm_apply_apply v).symm
    · exact congrArg (fun z => a.formI hℓ m ((𝒞.M x).cF z)) ((a.formI hℓ m).symm_apply_apply v).symm
    · exact congrArg (𝒞.M x).rF ((a.formI hℓ m).symm_apply_apply v).symm
  comm x y h := spliceComm_S (𝒞.disj x y h) _ _
  comm' x y h := spliceComm_F (𝒞.disj x y h) _ _
  even x := even_par_zero (by omega) _

variable (hc : IsCxMatched B) (hc' : IsCxMatched B') (u : EndOrs 𝓕 m ℓ)

omit [DecidableEq W.Γ] [Fintype W.Γ] in
lemma secI_J (v) : a.secI hB hB' hℓ m (secJ m hB hc hℓ v) = secJ m hB' hc' hℓ (a.secI hB hB' hℓ m v) := BunMap.sev_ext fun (y : X.S) hy => by
  have h1 := a.secI_apply hB hB' hℓ (secJ m hB hc hℓ v) y
  have h2 := (BunMap.J hc).secMap_apply (m := m) (hB := hB) (hB' := hB) (hℓ := hℓ) v y
  have h3 := (BunMap.J hc').secMap_apply (m := m) (hB := hB') (hB' := hB') (hℓ := hℓ) (a.secI hB hB' hℓ m v) y
  have h4 := a.secI_apply hB hB' hℓ v y
  refine h1.trans (h2.trans (Eq.trans ?_ h3.symm))
  exact (congrArg₂ (fun (L : F →L[ℝ] F) (z : F) => L z) (a.K y hy) h4).symm

omit [DecidableEq W.Γ] [Fintype W.Γ] in
lemma formI_J (v) : a.formI hℓ m (formJ m hc hℓ v) = formJ m hc' hℓ (a.formI hℓ m v) := BunMap.ev_ext fun (y : X.S) hy w => by
  have h1 := a.formI_apply hℓ (formJ m hc hℓ v) y w
  have h2 := congrArg (fun L : E2 →L[ℝ] F => L (shiftJ X.j κ y w)) ((BunMap.J hc).formMap_apply (m := m) (hℓ := hℓ) v y)
  have h3 := congrArg (fun L : E2 →L[ℝ] F => L w) ((BunMap.J hc').formMap_apply (m := m) (hℓ := hℓ) (a.formI hℓ m v) y)
  have h4 := a.formI_apply hℓ v y w
  refine h1.trans (h2.trans (Eq.trans ?_ h3.symm))
  exact (congrArg₂ (fun (L : F →L[ℝ] F) (z : F) => L z) (a.K y hy) h4).symm

include hc' in
/-- The operator with the loops `0` commutes with the complex structures of the sections and of the forms for `j`, up to compact operators. -/
theorem isCompactOperator_J : IsCompactOperator (((a.ex hB' h hA' hE').T ∅).1 ∘L secJ m hB hc (hℓ.trans (Nat.le_succ ℓ)) - formJ m hc hℓ ∘L ((a.ex hB' h hA' hE').T ∅).1) := by
  have k := isCompactOperator_crF_J (m := m) (hB := hB') (hℓ := hℓ) hc' (Cuts.isZeroOrder (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' ∅) (Cuts.hasFrame (W := W.withJ κ) (a.cuts hB' 𝒞 h) hE' ∅) (Cuts.zeroEnds (W := W.withJ κ) (a.cuts hB' 𝒞 h))
  refine (congrArg IsCompactOperator (funext fun v => (a.formI hℓ m).injective ?_)).mp ((k.comp_clm (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m : _ →L[ℝ] _)).clm_comp ((a.formI hℓ m).symm : _ →L[ℝ] _))
  have e1 := (a.term hB' 𝒞 h ∅).formI_op (m := m) (hB := hB) (hB' := hB') (hℓ := hℓ) (hA' := Cuts.isZeroOrder (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' ∅) (hE' := Cuts.hasFrame (W := W.withJ κ) (a.cuts hB' 𝒞 h) hE' ∅)
  have e2 := e1 (secJ m hB hc (hℓ.trans (Nat.le_succ ℓ)) v)
  have e3 := (a.formI_J hc hc' (((a.ex hB' h hA' hE').T ∅).1 v)).trans (congrArg (formJ m hc' hℓ) (e1 v))
  have e4 := congrArg (crF m hB' hℓ (Cuts.isZeroOrder (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' ∅) (Cuts.hasFrame (W := W.withJ κ) (a.cuts hB' 𝒞 h) hE' ∅)).1 (a.secI_J hB' hc hc' v)
  refine ((a.formI hℓ m).apply_symm_apply _).trans (Eq.symm ?_)
  exact (map_sub (a.formI hℓ m) _ _).trans (congrArg₂ (· - ·) (e2.trans e4) e3)

/-- **The orientations from which one starts.** -/
def start : (a.ex hB' h hA' hE').Start :=
  ⟨cplxOr (secJ_sq hc _) (formJ_sq hc hℓ) (a.isCompactOperator_J hB' h hA' hE' hc hc'), u, fun x => zeroOr (by omega) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x))⟩

/-- For all punctures the system gives the operator for `κ`. -/
theorem cpt_ex : Cpt (a.op hB hB' hℓ hA' hE') ((a.ex hB' h hA' hE').T Finset.univ) :=
  Cpt.conj _ _ (conjOp_spec _ _ _) (conjOp_spec _ _ _) (cpt_univ (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' hE')

set_option maxHeartbeats 1600000 in
/-- **The orientation for `κ`, carried to the sections and forms for `j`,** is the one of the system `ex`. -/
theorem glued_of_isSurfOr {l : List W.Γ} {𝒞' : Cuts (a.frames 𝓕) hB' hℓ m} {r : Or (crF m hB' hℓ hA' hE')} (hr : IsSurfOr (W := W.withJ κ) (𝓕 := a.frames 𝓕) 𝒞' hc' hA' hE' u l r) :
    EndExchange.Glued (a.start hB' h hA' hE' hc hc' u) l Finset.univ (tr (a.cpt_ex hB' h hA' hE') (conjOr (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm (a.formI hℓ m).symm (conjOp_spec _ _ _) r)) := by
  have hT : ∀ s, Near (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm (a.formI hℓ m).symm ((surfEx (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' hE').T s) ((a.ex hB' h hA' hE').T s) := fun s => near_of_eq (conjOp_spec _ _ _)
  have hs : ∀ (x : W.Γ) v, ((a.cuts hB' 𝒞 h).M x).spliceS.equiv.trans ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm.prodCongr (.refl ℝ _)) v = (((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm.prodCongr (.refl ℝ _)).trans (𝒞.M x).spliceS.equiv) v := fun x v => by
    refine Prod.ext ?_ rfl
    change (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m ((𝒞.M x).cS ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm v.1)) - a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m ((𝒞.M x).eS v.2)) =
      (𝒞.M x).cS ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm v.1) - (𝒞.M x).eS v.2
    rw [← map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have hf : ∀ (x : W.Γ) v, ((a.cuts hB' 𝒞 h).M x).spliceF.equiv.trans ((a.formI hℓ m).symm.prodCongr (.refl ℝ _)) v = (((a.formI hℓ m).symm.prodCongr (.refl ℝ _)).trans (𝒞.M x).spliceF.equiv) v := fun x v => by
    refine Prod.ext ?_ rfl
    change (a.formI hℓ m).symm (a.formI hℓ m ((𝒞.M x).cF ((a.formI hℓ m).symm v.1)) - a.formI hℓ m ((𝒞.M x).eF v.2)) = (𝒞.M x).cF ((a.formI hℓ m).symm v.1) - (𝒞.M x).eF v.2
    rw [← map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have key := EndExchange.Glued.map (𝔬 := surfStart (W := W.withJ κ) (a.cuts hB' 𝒞 h) hc' hA' hE' u) (𝔬₁ := a.start hB' h hA' hE' hc hc' u) (b := fun _ => .refl ℝ _) (b' := fun _ => .refl ℝ _) hT (fun x => near_id _) (fun x => near_id _)
    (glue_cplxOr (hT ∅) (secJ_sq hc' _) (formJ_sq hc' hℓ) (secJ_sq hc _) (formJ_sq hc hℓ) (isCompactOperator_crF_J (hB := hB') hc' (Cuts.isZeroOrder (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' ∅) (Cuts.hasFrame (W := W.withJ κ) (a.cuts hB' 𝒞 h) hE' ∅) (Cuts.zeroEnds (W := W.withJ κ) (a.cuts hB' 𝒞 h)))
      (a.isCompactOperator_J hB' h hA' hE' hc hc') (fun v => (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).injective (by rw [a.secI_J hB' hc hc', ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]))
      fun v => (a.formI hℓ m).injective (by rw [a.formI_J hc hc', ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]))
    (fun x => glue_refl _ _) (fun x => glue_refl _ _) (fun s s' x hx e q => glue_congr _ _ (hs x) (hf x) q) (hr.cuts (W := W.withJ κ) (a.cuts hB' 𝒞 h))
  have k := (near_refl (cpt_univ (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' hE')).trans (hT Finset.univ)
  have k' : Near (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm (a.formI hℓ m).symm (crF m hB' hℓ hA' hE') ((a.ex hB' h hA' hE').T Finset.univ) := k.congr (fun _ => rfl) fun _ => rfl
  have e1 : glue (hT Finset.univ) (SFT.Orientation.tr (cpt_univ (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' hE') r) = glue k' r := by
    rw [← glue_refl_eq_tr (cpt_univ (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' hE')]
    exact (glue_glue _ _ k r).trans (glue_congr k k' (fun _ => rfl) (fun _ => rfl) r)
  have e2 := glue_eq k' (conjOp_spec _ _ _) (a.cpt_ex hB' h hA' hE') r
  exact Eq.mp (congrArg (EndExchange.Glued _ _ _) (e1.trans e2)) key


end Shifted

end SFT.Orientation
