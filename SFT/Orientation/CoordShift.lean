import SFT.Orientation.CutChange
import SFT.Orientation.SurfaceRot

/-!
# The exchange at a puncture for two coordinates which differ by a local map of the surfaces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientation of an operator depends on the asymptotic markers, not on the coordinates); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`φ`, `φ'` are holomorphic coordinates at the punctures `x`, `x'` of two surfaces, and `φ' = φ ∘ τ` near `x'`, `τ` a local map of the surfaces. For one surface these are two coordinates at the same puncture. `R_φ` is the exchange of the end `x` with the end of a cylinder, `(h, u) ↦ (c h - s u∘φ, s h∘φ⁻¹ + c u)` in the frames.

* `Reading`: the values of sections, or of forms on the vector field `∂_s`, at the points near `x`.
* `IsExch`: the formulas of the exchange for these values.
* `Shift`: the local map `τ`; `Shift.cut`: the cut-off functions `c ∘ τ`.
* `IsPull`: a linear map `W : E × P → E' × P'` which near `x'` is `h ↦ h ∘ τ`, and which takes `(h, 0)` to `(h ∘ τ, 0)` if `h` has its support near `x`. For example `P` are the functions on a further cylinder, or the constants at some other places.
* **`Shift.isPull`**: `W = J_{φ'}⁻¹ J_φ`, for the exchanges `J` with the further cylinder, is such a map.
* **`IsPull.square`**: `R_{φ'} W = W R_φ`, if the cut-off functions correspond under `τ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {X' : NodedSurface} {W' : EndSystem X'} {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {B' : W'.EndBundle F'} {A' : X'.S → F' →L[ℝ] E2 →L[ℝ] F'}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} {Φ' : B'.Frame V A'}

/-! ## 1. The values -/

section Read

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]

/-- **The values of the elements of `E`** at the points of the surface: `ev` are the values, and `e` those which are read by the frame `Φ`. -/
structure Reading (Φ : B.Frame V A) (ev : X.S → E →ₗ[ℝ] G) (e : X.S → E →ₗ[ℝ] F) : Prop where
  of_ev : ∀ y h, ev y h = 0 → e y h = 0
  inj : ∀ y ∈ Φ.U, y ∉ W.pts → ∀ h, e y h = 0 → ev y h = 0
  proj : ∀ y ∈ Φ.U, y ∉ W.pts → ∀ h, B.P y (e y h) = e y h

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **The formulas of the exchange** `(h, u) ↦ (c h - ε s u, ε s h + c u)`; `ε = 1` for the exchange, `ε = -1` for its inverse. -/
structure IsExch (Φ : B.Frame V A) (ev : X.S → E →ₗ[ℝ] G) (e : X.S → E →ₗ[ℝ] F) (hk : 2 ≤ k) (C : Φ.EndCut) (ε : ℝ) (R : E × Mdl.Sp V k hd → E × Mdl.Sp V k hd) : Prop where
  fst : ∀ h u, ∀ y ∈ Φ.U, y ∉ W.pts → e y (R (h, u)).1 = C.c y • e y h - (ε * C.χ.χ y) • Φ.Λ y (Mdl.pval hk u (Φ.φ y))
  off : ∀ h u, ∀ y ∉ tsupport C.χ.χ, ev y (R (h, u)).1 = ev y h
  snd : ∀ h u p, Mdl.val hk (R (h, u)).2 p = Frame.rd Φ.φ (fun y => (ε * C.χ.χ y) • Φ.Λ' y (e y h)) p + C.cc p • Mdl.val hk u p

end Read

/-! ## 2. The local map -/

/-- **The coordinates of `Φ'` and of `Φ` differ by the local map `τ`** of the surfaces. -/
structure Shift (Φ : B.Frame V A) (Φ' : B'.Frame V A') where
  τ : OpenPartialHomeomorph X'.S X.S
  sub : τ.target ⊆ Φ.U
  sub' : τ.source ⊆ Φ'.U
  φ_eq : ∀ y ∈ τ.source, Φ'.φ y = Φ.φ (τ y)
  pts : ∀ y ∈ τ.source, y ∉ W'.pts → τ y ∉ W.pts
  smooth : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ τ τ.source

namespace Shift

variable (σ : Shift Φ Φ')

lemma cyl_of {p : ℝ × ℝ} (hp : p ∈ EndBundle.cyl X' Φ'.φ σ.τ.source) : p ∈ EndBundle.cyl X Φ.φ σ.τ.target ∧ X.polar Φ.φ p = σ.τ (X'.polar Φ'.φ p) := by
  have h1 : Φ.φ (σ.τ (X'.polar Φ'.φ p)) = expPolar p := (σ.φ_eq _ hp.2).symm.trans (Φ'.φ.right_inv hp.1)
  have h2 : σ.τ (X'.polar Φ'.φ p) ∈ Φ.φ.source := Φ.sub (σ.sub (σ.τ.map_source hp.2))
  have h3 : X.polar Φ.φ p = σ.τ (X'.polar Φ'.φ p) := by rw [NodedSurface.polar, ← h1, Φ.φ.left_inv h2]
  exact ⟨⟨h1 ▸ Φ.φ.map_source h2, h3 ▸ σ.τ.map_source hp.2⟩, h3⟩

lemma cyl_to {p : ℝ × ℝ} (hp : p ∈ EndBundle.cyl X Φ.φ σ.τ.target) : p ∈ EndBundle.cyl X' Φ'.φ σ.τ.source := by
  have hy := σ.τ.map_target hp.2
  have h1 : Φ'.φ (σ.τ.symm (X.polar Φ.φ p)) = expPolar p := by rw [σ.φ_eq _ hy, σ.τ.right_inv hp.2]; exact Φ.φ.right_inv hp.1
  have h2 := Φ'.sub (σ.sub' hy)
  have h3 : X'.polar Φ'.φ p = σ.τ.symm (X.polar Φ.φ p) := by rw [NodedSurface.polar, ← h1, Φ'.φ.left_inv h2]
  exact ⟨h1 ▸ Φ'.φ.map_source h2, h3 ▸ hy⟩

end Shift

/-! ## 3. The map `W` -/

section Pull

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G] {E' G' : Type*} [AddCommGroup E'] [Module ℝ E'] [AddCommGroup G'] [Module ℝ G']
  {ev : X.S → E →ₗ[ℝ] G} {e : X.S → E →ₗ[ℝ] F} {ev' : X'.S → E' →ₗ[ℝ] G'} {e' : X'.S → E' →ₗ[ℝ] F'} {P P' : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P'] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {d' : ℝ} {hd' : 0 ≤ d'} {hk : 2 ≤ k}

/-- **`w` is `h ↦ h ∘ τ` near `x`**, in the frames, and takes `(g, 0)` to `(g ∘ τ, 0)` if `g` has its support near `x`. -/
structure IsPull (σ : Shift Φ Φ') (ev : X.S → E →ₗ[ℝ] G) (e : X.S → E →ₗ[ℝ] F) (ev' : X'.S → E' →ₗ[ℝ] G') (e' : X'.S → E' →ₗ[ℝ] F') (w : (E × P) →ₗ[ℝ] (E' × P')) : Prop where
  near : ∀ y ∈ σ.τ.source, y ∉ W'.pts → ∀ v, Φ'.Λ' y (e' y (w v).1) = Φ.Λ' (σ.τ y) (e (σ.τ y) v.1)
  snd : ∀ g, (∀ y ∉ σ.τ.target, ev y g = 0) → (w (g, 0)).2 = 0
  off : ∀ g, (∀ y ∉ σ.τ.target, ev y g = 0) → ∀ y ∉ σ.τ.source, y ∉ W'.pts → ev' y (w (g, 0)).1 = 0

/-- The exchange `J_φ` takes `(g, 0)` to `(0, g ∘ φ⁻¹)`, if the support of `g` is near `x`. -/
theorem Shift.pull_aux (σ : Shift Φ Φ') (he : Reading Φ ev e) (hext : ∀ h, (∀ y ∉ W.pts, ev y h = 0) → h = 0) {D : Φ.EndCut} (hD : ∀ y ∈ σ.τ.target, D.c y = 0 ∧ D.χ.χ y = 1)
    {J : E × Mdl.Sp V k hd → E × Mdl.Sp V k hd} (hJ : IsExch Φ ev e hk D 1 J) {g : E} (hg : ∀ y ∉ σ.τ.target, ev y g = 0) :
    (J (g, 0)).1 = 0 ∧ ∀ p ∉ EndBundle.cyl X Φ.φ σ.τ.target, Mdl.val hk (J (g, 0)).2 p = 0 := by
  have h0 : ∀ p, Mdl.val hk (0 : Mdl.Sp V k hd) p = 0 := fun p => map_zero (Mdl.valL hk p)
  refine ⟨hext _ fun y hW => ?_, fun p hp => ?_⟩
  · by_cases hU : y ∈ Φ.U
    · refine he.inj y hU hW _ ?_
      obtain ⟨q, -, hq, -⟩ := Φ.exists_cyl hU hW
      rw [hJ.fst _ _ y hU hW, ← hq, Mdl.pval_expPolar, h0, map_zero, smul_zero, sub_zero]
      by_cases hy : y ∈ σ.τ.target
      · rw [(hD y hy).1, zero_smul]
      · rw [he.of_ev y g (hg y hy), smul_zero]
    · rw [hJ.off _ _ y fun h => hU (D.χ.supp h)]
      exact hg y fun h => hU (σ.sub h)
  · rw [hJ.snd, h0, smul_zero, add_zero]
    exact Φ.rd_notMem (C := σ.τ.target) (fun y hy => by rw [he.of_ev y g (hg y hy), map_zero, smul_zero]) hp

/-- **`J_{φ'}⁻¹ J_φ`**, for the exchanges with a further cylinder, if the cut-off functions of `J` are `c = 0`, `s = 1` where `τ` is defined. -/
theorem Shift.isPull (σ : Shift Φ Φ') {ev' : X'.S → E →ₗ[ℝ] G'} {e' : X'.S → E →ₗ[ℝ] F'} (he : Reading Φ ev e) (he' : Reading Φ' ev' e') (hext : ∀ h, (∀ y ∉ W.pts, ev y h = 0) → h = 0) {D : Φ.EndCut} {D' : Φ'.EndCut} (hD : ∀ y ∈ σ.τ.target, D.c y = 0 ∧ D.χ.χ y = 1) (hD' : ∀ y ∈ σ.τ.source, D'.c y = 0 ∧ D'.χ.χ y = 1)
    {J J' : E × Mdl.Sp V k hd → E × Mdl.Sp V k hd} (hJ : IsExch Φ ev e hk D 1 J) (hJ' : IsExch Φ' ev' e' hk D' (-1) J') {w : (E × Mdl.Sp V k hd) →ₗ[ℝ] (E × Mdl.Sp V k hd)} (hw : ∀ v, w v = J' (J v)) : IsPull σ ev e ev' e' w where
  near y hy hW v := by
    obtain ⟨h, u⟩ := v
    obtain ⟨p, hpU, hp, hpy⟩ := Φ'.exists_cyl (σ.sub' hy) hW
    have hp' : p ∈ EndBundle.cyl X' Φ'.φ σ.τ.source := ⟨hpU.1, by rw [hpy]; exact hy⟩
    obtain ⟨h1, h2⟩ := σ.cyl_of hp'
    rw [hpy] at h2
    have h3 : p ∈ EndBundle.cyl X Φ.φ Φ.U := ⟨h1.1, σ.sub h1.2⟩
    have hz := σ.τ.map_source hy
    rw [hw, show J (h, u) = ((J (h, u)).1, (J (h, u)).2) from rfl, hJ'.fst _ _ y (σ.sub' hy) hW, (hD' y hy).1, (hD' y hy).2, ← hp, Mdl.pval_expPolar, hJ.snd, Φ.rd_mem h3, D.cc_mem h3, h2, (hD _ hz).1, (hD _ hz).2]
    simp only [zero_smul, zero_sub, add_zero, mul_one, one_smul, neg_smul, neg_neg]
    exact Φ'.inv y (σ.sub' hy) hW _
  snd g hg := by
    have key := σ.pull_aux he hext hD hJ hg
    rw [hw, show J (g, 0) = (0, (J (g, 0)).2) from Prod.ext key.1 rfl]
    refine Mdl.val_injective hk fun p => ?_
    have hz : ∀ y, e' y (0 : E) = 0 := fun y => map_zero _
    rw [hJ'.snd]
    simp only [hz, map_zero, smul_zero]
    have h0 : Mdl.val hk (0 : Mdl.Sp V k hd) p = 0 := map_zero (Mdl.valL hk p)
    rw [show Frame.rd Φ'.φ (fun _ => (0 : V)) p = 0 from Φ'.rd_notMem (C := ∅) (fun _ _ => rfl) fun h => h.2, zero_add, h0]
    by_cases hp : p ∈ EndBundle.cyl X' Φ'.φ σ.τ.source
    · rw [D'.cc_mem ⟨hp.1, σ.sub' hp.2⟩, (hD' _ hp.2).1, zero_smul]
    · rw [key.2 p fun h => hp (σ.cyl_to h), smul_zero]
  off g hg y hy hW := by
    have key := σ.pull_aux he hext hD hJ hg
    rw [hw, show J (g, 0) = (0, (J (g, 0)).2) from Prod.ext key.1 rfl]
    by_cases hU : y ∈ Φ'.U
    · refine he'.inj y hU hW _ ?_
      obtain ⟨p, hpU, hp, hpy⟩ := Φ'.exists_cyl hU hW
      rw [hJ'.fst _ _ y hU hW, map_zero, smul_zero, ← hp, Mdl.pval_expPolar, key.2 p fun h => hy (hpy ▸ (σ.cyl_to h).2), map_zero, smul_zero, sub_zero]
    · rw [hJ'.off _ _ y fun h => hU (D'.χ.supp h), map_zero]

/-- **`R_{φ'} W = W R_φ`**: `R_φ`, `R_{φ'}` are the exchanges with a cylinder on which `W` does not act, with cut-off functions which correspond under `τ`. -/
theorem IsPull.square {σ : Shift Φ Φ'} {w : (E × P) →ₗ[ℝ] (E' × P')} (hw : IsPull σ ev e ev' e' w) (he' : Reading Φ' ev' e') (hext : ∀ h, (∀ y ∉ W'.pts, ev' y h = 0) → h = 0) {C : Φ.EndCut} {C' : Φ'.EndCut} (hC : tsupport C.χ.χ ⊆ σ.τ.target)
    (hC' : tsupport C'.χ.χ ⊆ σ.τ.source) (hc : ∀ y ∈ σ.τ.source, C'.c y = C.c (σ.τ y) ∧ C'.χ.χ y = C.χ.χ (σ.τ y)) {R : E × Mdl.Sp V k hd → E × Mdl.Sp V k hd} {R' : E' × Mdl.Sp V k hd' → E' × Mdl.Sp V k hd'} (hR : IsExch Φ ev e hk C 1 R) (hR' : IsExch Φ' ev' e' hk C' 1 R')
    {b : Mdl.Sp V k hd → Mdl.Sp V k hd'} (hb : ∀ u p, Mdl.val hk (b u) p = Mdl.val hk u p) (h : E) (v : P) (u : Mdl.Sp V k hd) :
    R' ((w (h, v)).1, b u) = ((w ((R (h, u)).1, v)).1, b (R (h, u)).2) ∧ (w ((R (h, u)).1, v)).2 = (w (h, v)).2 := by
  have hg : ∀ y ∉ σ.τ.target, ev y ((R (h, u)).1 - h) = 0 := fun y hy => by rw [map_sub, hR.off _ _ y fun h => hy (hC h), sub_self]
  have e1 : w ((R (h, u)).1, v) = w (h, v) + w ((R (h, u)).1 - h, 0) := by rw [← map_add]; exact congrArg w (Prod.ext (add_sub_cancel _ _).symm (add_zero v).symm)
  have e2 : (w ((R (h, u)).1, v)).2 = (w (h, v)).2 := by rw [e1, Prod.snd_add, hw.snd _ hg, add_zero]
  have hb' : ∀ u z, Mdl.pval hk (b u) z = Mdl.pval hk u z := fun u z => by
    by_cases hz : z = 0
    · rw [hz, Mdl.pval_zero, Mdl.pval_zero]
    · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hz
      rw [Mdl.pval_expPolar, Mdl.pval_expPolar, hb]
  have hΛ : ∀ y ∈ Φ'.U, y ∉ W'.pts → ∀ g, Φ'.Λ y (Φ'.Λ' y (e' y g)) = e' y g := fun y hU hW g => by rw [Φ'.proj y hU hW, he'.proj y hU hW]
  refine ⟨Prod.ext (sub_eq_zero.1 (hext _ fun y hW => ?_)) (Mdl.val_injective hk fun p => ?_), e2⟩
  · by_cases hy : y ∈ σ.τ.source
    · have hU := σ.sub' hy
      have hz := σ.sub (σ.τ.map_source hy)
      have hzW := σ.pts y hy hW
      refine he'.inj y hU hW _ ?_
      rw [map_sub, sub_eq_zero, hR'.fst _ _ y hU hW, ← hΛ y hU hW (w (h, v)).1, hw.near y hy hW, ← hΛ y hU hW (w ((R (h, u)).1, v)).1, hw.near y hy hW, hR.fst _ _ _ hz hzW, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, Φ.inv _ hz hzW, hb',
        (hc y hy).1, (hc y hy).2, σ.φ_eq y hy]
    · rw [map_sub, hR'.off _ _ y fun h => hy (hC' h), e1, Prod.fst_add, map_add, hw.off _ hg y hy hW, add_zero, sub_self]
  · rw [hR'.snd, hb, hb, hR.snd]
    by_cases hp : p ∈ EndBundle.cyl X' Φ'.φ σ.τ.source
    · obtain ⟨h1, h2⟩ := σ.cyl_of hp
      have a1 : p ∈ EndBundle.cyl X Φ.φ Φ.U := ⟨h1.1, σ.sub h1.2⟩
      have a2 : p ∈ EndBundle.cyl X' Φ'.φ Φ'.U := ⟨hp.1, σ.sub' hp.2⟩
      rw [Φ.rd_mem a1, Φ'.rd_mem a2, C.cc_mem a1, C'.cc_mem a2, h2, (hc _ hp.2).1, (hc _ hp.2).2, hw.near _ hp.2 (Φ'.polar_notMem a2)]
    · have h1 : p ∉ EndBundle.cyl X Φ.φ σ.τ.target := fun h => hp (σ.cyl_to h)
      rw [Φ.rd_notMem (C := σ.τ.target) (fun y hy => by rw [C.chi_zero fun h => hy (hC h), mul_zero, zero_smul]) h1, Φ'.rd_notMem (C := σ.τ.source) (fun y hy => by rw [C'.chi_zero fun h => hy (hC' h), mul_zero, zero_smul]) hp,
        C.cc_notMem fun h => h1 ⟨h.1, hC h.2⟩, C'.cc_notMem fun h => hp ⟨h.1, hC' h.2⟩]

end Pull

/-! ## 4. The cut-off functions -/

open Classical in
/-- **The cut-off functions `c ∘ τ`**, if the support of `s` is where `τ⁻¹` is defined. -/
def Shift.cut (σ : Shift Φ Φ') (hx : Φ'.x ∈ σ.τ.source) (hτ : σ.τ Φ'.x = Φ.x) (C : Φ.EndCut) (hC : tsupport C.χ.χ ⊆ σ.τ.target) : Φ'.EndCut :=
  have hK : IsClosed (σ.τ.symm '' tsupport C.χ.χ) := ((isClosed_tsupport _).isCompact.image_of_continuousOn (σ.τ.continuousOn_symm.mono hC)).isClosed
  have hK' : σ.τ.symm '' tsupport C.χ.χ ⊆ σ.τ.source := image_subset_iff.2 fun y hy => σ.τ.map_target (hC hy)
  have h0 : ∀ y ∉ σ.τ.symm '' tsupport C.χ.χ, y ∈ σ.τ.source → σ.τ y ∉ tsupport C.χ.χ := fun y hy hs h => hy ⟨_, h, σ.τ.left_inv hs⟩
  have a1 : ∀ y ∉ σ.τ.symm '' tsupport C.χ.χ, (if y ∈ σ.τ.source then C.χ.χ (σ.τ y) else 0) = 0 := fun y hy => by
    split_ifs with hs
    · exact C.chi_zero (h0 y hy hs)
    · rfl
  have a2 : ∀ y ∉ σ.τ.symm '' tsupport C.χ.χ, (if y ∈ σ.τ.source then C.c (σ.τ y) else 1) = 1 := fun y hy => by
    split_ifs with hs
    · exact C.off _ (h0 y hy hs)
    · rfl
  have hsupp : tsupport (fun y => if y ∈ σ.τ.source then C.χ.χ (σ.τ y) else 0) ⊆ σ.τ.symm '' tsupport C.χ.χ := closure_minimal (fun y hy => by_contra fun h => hy (a1 y h)) hK
  have sm : ∀ (f : X.S → ℝ) (r : ℝ), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f → (∀ y ∉ σ.τ.symm '' tsupport C.χ.χ, (if y ∈ σ.τ.source then f (σ.τ y) else r) = r) → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => if y ∈ σ.τ.source then f (σ.τ y) else r := fun f r hf h y => by
    by_cases hy : y ∈ σ.τ.source
    · refine ((hf _).comp y ((σ.smooth y hy).contMDiffAt (σ.τ.open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [σ.τ.open_source.mem_nhds hy] with z hz
      exact if_pos hz
    · refine (contMDiffAt_const (c := r)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (hK' h)] with z hz
      exact h z hz
  have nr : ∀ (f : X.S → ℝ) (r : ℝ), (∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x) → (∀ y ∉ σ.τ.symm '' tsupport C.χ.χ, (if y ∈ σ.τ.source then f (σ.τ y) else r) = r) →
      ∀ x ∈ W'.pts, ∀ᶠ y in 𝓝 x, (if y ∈ σ.τ.source then f (σ.τ y) else r) = if x ∈ σ.τ.source then f (σ.τ x) else r := fun f r hf h x hxW => by
    by_cases hy : x ∈ σ.τ.source
    · have hxx : x = Φ'.x := Φ'.pt x (σ.sub' hy) hxW
      by_cases hP : Φ.x ∈ W.pts
      · have h0 : σ.τ x = Φ.x := by rw [hxx, hτ]
        have h1 : ∀ᶠ y in 𝓝 x, f (σ.τ y) = f (σ.τ x) := (σ.τ.continuousAt hy).eventually (p := fun z => f z = f (σ.τ x)) (by rw [h0]; exact hf _ hP)
        filter_upwards [σ.τ.open_source.mem_nhds hy, h1] with z hz h2
        rw [if_pos hz, if_pos hy, h2]
      · have h3 : x ∉ σ.τ.symm '' tsupport C.χ.χ := by
          rintro ⟨z, hz, hzx⟩
          have : z = Φ.x := by rw [← hτ, ← hxx, ← hzx, σ.τ.right_inv (hC hz)]
          exact (Φ.off.resolve_left hP) (this ▸ C.χ.supp hz)
        filter_upwards [hK.isOpen_compl.mem_nhds h3] with z hz
        rw [h z hz, h x h3]
    · have h3 : x ∉ σ.τ.symm '' tsupport C.χ.χ := fun h => hy (hK' h)
      filter_upwards [hK.isOpen_compl.mem_nhds h3] with z hz
      rw [h z hz, h x h3]
  { χ := ⟨fun y => if y ∈ σ.τ.source then C.χ.χ (σ.τ y) else 0, sm _ 0 C.χ.smooth a1, hsupp.trans (hK'.trans σ.sub'), nr _ 0 C.χ.near a1⟩
    c := fun y => if y ∈ σ.τ.source then C.c (σ.τ y) else 1
    smooth_c := sm _ 1 C.smooth_c a2
    near_c := nr _ 1 C.near_c a2
    sq := fun y => by
      by_cases hy : y ∈ σ.τ.source
      · simp only [if_pos hy]; exact C.sq _
      · simp only [if_neg hy]; norm_num
    off := fun y hy => by
      by_cases hs : y ∈ σ.τ.source
      · have h1 : C.χ.χ (σ.τ y) = 0 := (if_pos hs).symm.trans (image_eq_zero_of_notMem_tsupport (f := fun y => if y ∈ σ.τ.source then C.χ.χ (σ.τ y) else 0) hy)
        by_cases h2 : σ.τ y ∈ tsupport C.χ.χ
        · exfalso
          refine hy ?_
          have h3 : σ.τ.symm (σ.τ y) = y := σ.τ.left_inv hs
          rw [tsupport, mem_closure_iff_nhds]
          intro N hN
          have h4 : ∀ᶠ z in 𝓝 (σ.τ y), σ.τ.symm z ∈ N ∩ σ.τ.source ∧ z ∈ σ.τ.target := ((σ.τ.continuousAt_symm (σ.τ.map_source hs)).eventually (by rw [h3]; exact Filter.inter_mem hN (σ.τ.open_source.mem_nhds hs))).and (σ.τ.open_target.mem_nhds (σ.τ.map_source hs))
          obtain ⟨z, ⟨⟨z1, z2⟩, z3⟩, z4⟩ := mem_closure_iff_nhds.1 h2 _ h4
          refine ⟨_, z1, ?_⟩
          change (if σ.τ.symm z ∈ σ.τ.source then C.χ.χ (σ.τ (σ.τ.symm z)) else 0) ≠ 0
          rw [if_pos z2, σ.τ.right_inv z3]; exact z4
        · exact (if_pos hs).trans (C.off _ h2)
      · exact if_neg hs
    at_x := by change (if _ then _ else _) = _; rw [if_pos hx, hτ, C.at_x]
    ge := fun p hp => by
      obtain ⟨z, hz, hzp⟩ := hsupp hp.2
      have h1 : p ∈ EndBundle.cyl X' Φ'.φ σ.τ.source := ⟨hp.1, hK' (hsupp hp.2)⟩
      obtain ⟨h2, h3⟩ := σ.cyl_of h1
      exact C.ge p ⟨h2.1, by rw [h3, ← hzp, σ.τ.right_inv (hC hz)]; exact hz⟩ }

theorem Shift.cut_eq (σ : Shift Φ Φ') (hx : Φ'.x ∈ σ.τ.source) (hτ : σ.τ Φ'.x = Φ.x) (C : Φ.EndCut) (hC : tsupport C.χ.χ ⊆ σ.τ.target) : ∀ y ∈ σ.τ.source, (σ.cut hx hτ C hC).c y = C.c (σ.τ y) ∧ (σ.cut hx hτ C hC).χ.χ y = C.χ.χ (σ.τ y) :=
  fun _ hy => ⟨if_pos hy, if_pos hy⟩

theorem Shift.cut_supp (σ : Shift Φ Φ') (hx : Φ'.x ∈ σ.τ.source) (hτ : σ.τ Φ'.x = Φ.x) (C : Φ.EndCut) (hC : tsupport C.χ.χ ⊆ σ.τ.target) : tsupport (σ.cut hx hτ C hC).χ.χ ⊆ σ.τ.source := by
  classical
  have hK : IsClosed (σ.τ.symm '' tsupport C.χ.χ) := ((isClosed_tsupport _).isCompact.image_of_continuousOn (σ.τ.continuousOn_symm.mono hC)).isClosed
  refine (closure_minimal (fun y (hy : (σ.cut hx hτ C hC).χ.χ y ≠ 0) => by_contra fun h => hy ?_) hK).trans (image_subset_iff.2 fun y hy => σ.τ.map_target (hC hy))
  change (if y ∈ σ.τ.source then C.χ.χ (σ.τ y) else 0) = 0
  split_ifs with hs
  · exact C.chi_zero fun h' => h ⟨_, h', σ.τ.left_inv hs⟩
  · rfl

theorem Shift.cut_pos (σ : Shift Φ Φ') (hx : Φ'.x ∈ σ.τ.source) (hτ : σ.τ Φ'.x = Φ.x) (C : Φ.EndCut) (hC : tsupport C.χ.χ ⊆ σ.τ.target) (h : AnglePos C) : AnglePos (σ.cut hx hτ C hC) := fun y => by
  classical
  change 0 ≤ (if y ∈ σ.τ.source then C.c (σ.τ y) else 1) ∧ 0 ≤ (if y ∈ σ.τ.source then C.χ.χ (σ.τ y) else 0)
  split_ifs
  · exact h _
  · exact ⟨zero_le_one, le_rfl⟩

end SFT.Orientation
