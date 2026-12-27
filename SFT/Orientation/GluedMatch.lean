import SFT.Orientation.MatchLevels
import SFT.Orientation.AlongPath

/-!
# The gluing map of the matched operators takes an orientation to the glued one

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`T` is the linearization at the building, on all variables of the chart, and `T'` the operator of the floors with common constants at the interface. They agree on a subspace `G` of finite codimension in both spaces. Let `𝒮` be a stabilization of `T'` by forms and conditions, where some of the conditions define `G`.

* `Stab.cutK`: the stabilization of the restriction to `G` by the same forms and the other conditions. **`Stab.good_cutK`**: with the complement of `G` as conditions it is good at `T`.
* **`PathNear.map_eq_of_glued`**: let the transport along a path from `T` be the one through this stabilization, and let a gluing map `Q` of `T'` agree on `G` with the end of the path. If an orientation `r` of the glued operator has by the glued forms and conditions the reading of `o`, then `Q` takes `o` to `r ⊕ (1 ⊗ 1*)`.

The index and the number of pairs are arbitrary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E E' F F' G C K N N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
  {H H₀ L L₀ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [CompleteSpace L₀]
  {e : E ≃L[ℝ] (G × N)} {T : FredholmOp E F} {T' : FredholmOp E' F'} (e' : E' ≃L[ℝ] (G × N')) (θ : F ≃L[ℝ] F')

/-- **The forms and the first conditions of `𝒮` on the common subspace `G`.** -/
def Stab.cutK (𝒮 : Stab E' F' C (K × N')) : Stab G F C K := ⟨(θ.symm : F' →L[ℝ] F) ∘L 𝒮.c, ContinuousLinearMap.fst ℝ K N' ∘L 𝒮.π ∘L inK e'⟩

variable {e' θ}

/-- The conditions of `𝒮` are those of `cutK` and the complement of `G`, up to a triangular map. -/
theorem Stab.exists_cutK (𝒮 : Stab E' F' C (K × N')) (B : N' ≃L[ℝ] N') (hB : ∀ v, (𝒮.π v).2 = B (e' v).2) : ∃ b : N' →L[ℝ] K, ∀ v, 𝒮.π v = triK B b ((𝒮.cutK e' θ).π (e' v).1, (e' v).2) :=
  exists_triK (A := (unitE E').symm) (𝒮.cutK e' θ).π 𝒮.π B (fun _ => rfl) hB

/-- **The stabilization is good at `T`**, if `𝒮` is good at `T'`. -/
theorem Stab.good_cutK (hT : ∀ x, T'.1 (e'.symm (x, 0)) = θ (T.1 (e.symm (x, 0)))) {𝒮 : Stab E' F' C (K × N')} (h𝒮 : 𝒮.Good T') (B : N' ≃L[ℝ] N') (hB : ∀ v, (𝒮.π v).2 = B (e' v).2) : ((𝒮.cutK e' θ).extK e).Good T := by
  obtain ⟨b, hb⟩ := 𝒮.exists_cutK (θ := θ) B hB
  have e1 : 𝒮 = (((𝒮.cutK e' θ).mapF θ).extK e').mapK (triK B b) := by
    have c1 : 𝒮.c = (((𝒮.cutK e' θ).mapF θ).extK e').c := ContinuousLinearMap.ext fun x => (θ.apply_symm_apply _).symm
    have c2 : 𝒮.π = (triK B b : (K × N') →L[ℝ] (K × N')) ∘L (((𝒮.cutK e' θ).mapF θ).extK e').π := ContinuousLinearMap.ext hb
    calc 𝒮 = ⟨𝒮.c, 𝒮.π⟩ := rfl
      _ = ⟨(((𝒮.cutK e' θ).mapF θ).extK e').c, (triK B b : (K × N') →L[ℝ] (K × N')) ∘L (((𝒮.cutK e' θ).mapF θ).extK e').π⟩ := by rw [← c2]; exact congrArg (fun c => (⟨c, 𝒮.π⟩ : Stab E' F' C (K × N'))) c1
  have h1 : ((𝒮.cutK e' θ).mapF θ).Good (resK e' T') := (Stab.good_extK (e := e') (T := T') (T₀ := resK e' T') fun _ => rfl).1 ((Stab.good_mapK (𝒮 := ((𝒮.cutK e' θ).mapF θ).extK e') (triK B b)).1 (e1 ▸ h𝒮))
  have e0 : ∀ x : G, (resK e' T').1 (ContinuousLinearEquiv.refl ℝ G x) = θ ((resK e T).1 x) := hT
  have h2 := (Stab.pull_good_iff e0).2 h1
  have h3 : ((𝒮.cutK e' θ).mapF θ).pull (ContinuousLinearEquiv.refl ℝ G) θ = 𝒮.cutK e' θ := by
    have c1 : (((𝒮.cutK e' θ).mapF θ).pull (ContinuousLinearEquiv.refl ℝ G) θ).c = (𝒮.cutK e' θ).c := ContinuousLinearMap.ext fun x => θ.symm_apply_apply _
    exact congrArg (fun c => (⟨c, (𝒮.cutK e' θ).π⟩ : Stab G F C K)) c1
  exact (Stab.good_extK (e := e) (T := T) (T₀ := resK e T) fun _ => rfl).2 (h3 ▸ h2)

set_option maxHeartbeats 1600000 in
/-- **The gluing map `Q` gives the orientation with the glued reading.** `P` is a path from `T`, along which the transport is the one through the stabilization `𝒮.cutK` and the complement of `G` (`hP`). On `G` the maps `(A, Γ)` of `Q` take the end of the path to `S ⊕ Φ` (`hs`), and the operators along the two paths agree up to compact ones (`hQ`). `𝒮'` consists of the glued forms (`hc`)
and of conditions which are those of `𝒮` on `G` (`hπ`), up to a map with positive determinant on the others. -/
theorem PathNear.map_eq_of_glued (hT : ∀ x, T'.1 (e'.symm (x, 0)) = θ (T.1 (e.symm (x, 0)))) {𝒮 : Stab E' F' C (K × N')} (h𝒮 : 𝒮.Good T') {B : N' ≃L[ℝ] N'} (hB0 : 0 < LinearMap.det (B : N' →ₗ[ℝ] N')) (hB : ∀ v, (𝒮.π v).2 = B (e' v).2)
    {P : C(I, FredholmOp E F)} (hP : GoodAlong T P ((𝒮.cutK e' θ).extK e) (Stab.good_cutK hT h𝒮 B hB)) {A : E' ≃L[ℝ] (H × H₀)} {Γ : F' ≃L[ℝ] (L × L₀)} {S : FredholmOp H L} {Φ : FredholmOp H₀ L₀} (Q : PathNear A Γ T' (prodOp S Φ)) (hΦ : IsIso Φ)
    (hQ : ∀ t, IsCompactOperator fun x : G => θ ((P t).1 (e.symm (x, 0))) - (Q.path t).1 (e'.symm (x, 0))) (hs : ∀ x, (prodOp S Φ).1 (A (e'.symm (x, 0))) = Γ (θ ((P 1).1 (e.symm (x, 0)))))
    {𝒮' : Stab H L C (K × N')} (hc : ∀ x, Γ (𝒮.c x) = (𝒮'.c x, 0)) (U : (K × N') ≃L[ℝ] (K × N')) (hU : 0 < LinearMap.det (U : (K × N') →ₗ[ℝ] (K × N'))) (hπ : ∀ v, 𝒮'.π (A v).1 = U ((𝒮.π (e'.symm ((e' v).1, 0))).1, (e' v).2)) :
    ∃ h' : 𝒮'.Good S, ∀ (o : Or T') (r : Or S), Stab.read h' r = Stab.read h𝒮 o → Q.map o = sumRay r (unitOr hΦ) := by
  obtain ⟨k, h₁, h3⟩ := hP
  obtain ⟨h₂, h', key⟩ := PathNear.exists_read_of_restrict' (𝒮' := 𝒮') θ hT P k _ h₁ h3 Q hΦ hQ hs U hU (fun x => (congrArg Γ (θ.apply_symm_apply _)).trans (hc x)) hπ
  refine ⟨h', fun o r hr => ?_⟩
  obtain ⟨r', r1, r2⟩ := key o
  obtain ⟨b, hb⟩ := 𝒮.exists_cutK (θ := θ) B hB
  have e1 : ((((𝒮.cutK e' θ).mapF θ).extK e').mapK (triK B b)) = 𝒮 := by
    have c1 : (((𝒮.cutK e' θ).mapF θ).extK e').c = 𝒮.c := ContinuousLinearMap.ext fun x => θ.apply_symm_apply _
    have c2 : (triK B b : (K × N') →L[ℝ] (K × N')) ∘L (((𝒮.cutK e' θ).mapF θ).extK e').π = 𝒮.π := (ContinuousLinearMap.ext hb).symm
    exact congrArg₂ Stab.mk c1 c2
  have g1 : ((((𝒮.cutK e' θ).mapF θ).extK e').mapK (triK B b)).Good T' := (Stab.good_mapK _).2 h₂
  have r3 : ∀ {𝒯 : Stab E' F' C (K × N')} (h : 𝒯.Good T') (_ : ((((𝒮.cutK e' θ).mapF θ).extK e').mapK (triK B b)) = 𝒯), Stab.read h o = Stab.read g1 o := by
    rintro _ h rfl; rfl
  have r4 : Stab.read h' r' = Stab.read h' r := r2.trans ((Stab.read_mapK_of_det (triK B b) (det_triK_pos hB0 b) h₂ g1 o).symm.trans ((r3 h𝒮 e1).symm.trans hr.symm))
  rw [r1, (Stab.read_bijective h').1 r4]

end SFT.Orientation
