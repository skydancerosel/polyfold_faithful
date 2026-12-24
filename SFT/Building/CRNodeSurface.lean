import SFT.Building.CRNodes
import SFT.Building.EndLocalization

/-!
# The Cauchy–Riemann operator at a node, on the spaces of a whole surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1 and §18.3; Hofer–Wysocki–Zehnder,
*Applications of Polyfold Theory I*, §4.4. The local statements are in `SFT/Building/CRNodes.lean`.

* `NeckData.isScSmooth_crSec`: the section `(p, h) ↦ π̂_{a(p)} 𝐋(a(p), p, h)` is sc-smooth over `{p ∈ D}`, `a = 0` included.
* **`exists_nodeOp`**: let `W` be a system of ends on the noded surface and `{x, x'}` a nodal pair with holomorphic coordinates `φ`, `φ'`. For
  a map `h` in the space of `W` let `c = h(x)` and `(h^x, h^y)` be the two ends of `h - c` in the coordinates `(s, t)`, `s ≥ 0`, and `s ≤ 0`. The
  map `(v, h) ↦ η(π̂_{a(v)} 𝐋(a(v), (v, c), (h^x, h^y)))` with values in the maps of class `H^{ℓ+m,δ_m}` on the surface is sc-smooth; `η` is the
  extension by zero with cut-off functions. The value `c` at the node is one of the finitely many parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Function
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Orbit SFT.Filler
open GWMemoir.Neck GWMemoir.SobAlg

noncomputable section

namespace SFT

/-- **The section `(p, h) ↦ π̂_{a(p)} 𝐋(a(p), p, h)` is sc-smooth**, `a = 0` included. -/
theorem Filler.NeckData.isScSmooth_crSec {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0)
    (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    IsScSmooth (E := (ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (F := pairSc ℓ δ h0.le hmono (Option ι)) (N.D ×ˢ univ)
      (N.crSec Dx Dy hℓ δ h0 hmono hβ) := by
  have hd : IsScDomain ((ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (N.D ×ˢ univ) :=
    SFT.Orbit.isScDomain_of_isOpen (N.isOpen_D.prod isOpen_univ)
  have f1 := (fstSc (ScBanach.const P) (pairSc (ℓ + 1) δ h0.le hmono (Option ι))).isScSmooth hd
  have f2 := (sndSc (ScBanach.const P) (pairSc (ℓ + 1) δ h0.le hmono (Option ι))).isScSmooth hd
  have f3 : IsScSmooth (E := (ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (F := ScBanach.const ℂ) (N.D ×ˢ univ)
      fun x => N.a x.1 :=
    IsScSmooth.of_contDiffOn_finiteDimensional hd (N.smooth_a.comp contDiff_fst.contDiffOn fun x hx => hx.1)
  have f4 := isScSmooth_crGlue_comp hℓ hβ Dx Dy hd f3 f1 f2 fun x hx => N.small _ hx.1
  exact isScSmooth_family_comp hd N.isOpen_D (fun n => N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono hβ n)) f1 f4 fun x hx => hx.1

namespace EndSystem

variable {X : NodedSurface} {W W' : EndSystem X} {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' : X.S}
  {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] {ℓ : ℕ}

/-- **The Cauchy–Riemann operator at a nodal pair, on the spaces of a noded surface.**
`R` is the value at the node and the two ends of `h - h(x)`; `E` is the extension by zero. The parameters of the local operator are `v` and the
value at the node; `N`, `Dx`, `Dy` are arbitrary, in particular the data of `SFT.Node`. -/
theorem exists_nodeOp (hℓ : 2 ≤ ℓ) (h : W.IsDisk φ x) (h' : W.IsDisk φ' x') (hx : x ∈ W.pts) (hx' : x' ∈ W.pts)
    (g : W'.IsDisk φ x) (g' : W'.IsDisk φ' x') {κ κ' : ℂ → ℝ} (hκ : W'.IsCut x κ) (hκ' : W'.IsCut x' κ')
    {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) (hw : ∀ m, δ m ≤ W.w m x ∧ δ m ≤ W.w m x')
    (hw' : ∀ m, (x ∈ W'.pts → W'.w m x ≤ δ m) ∧ (x' ∈ W'.pts → W'.w m x' ≤ δ m)) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (R : ScOperator (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (Nat.le_succ_of_le hℓ))
          ((ScBanach.const (Option ι → ℝ)).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))))
      (E : ScOperator (pairSc ℓ δ h0.le hmono (Option ι)) (W'.sp (SFT.Orbit.Tgt ι) ℓ hℓ)),
      (∀ m u, (R m u).1 = (vecE ι).symm (W.ev (SFT.Orbit.Tgt ι) (Nat.le_succ_of_le hℓ) m x u)) ∧
      (∀ m u i (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) (SFT.Orbit.modP (ℓ + 1) δ h0.le hmono) (m := m) (show 2 ≤ ℓ + 1 + m by omega) ((R m u).2.1 i) (s, (t : S1)) =
        (vecE ι).symm (W.ev (SFT.Orbit.Tgt ι) (Nat.le_succ_of_le hℓ) m (X.polar φ (s, t)) u - W.ev (SFT.Orbit.Tgt ι) (Nat.le_succ_of_le hℓ) m x u) i) ∧
      (∀ m u i (s : Iic (0 : ℝ)) (t : ℝ), fnC (Iic 0) (SFT.Orbit.modN (ℓ + 1) δ h0.le hmono) (m := m) (show 2 ≤ ℓ + 1 + m by omega) ((R m u).2.2 i) (s, (t : S1)) =
        (vecE ι).symm (W.ev (SFT.Orbit.Tgt ι) (Nat.le_succ_of_le hℓ) m (X.polar φ' (-s, -t)) u -
          W.ev (SFT.Orbit.Tgt ι) (Nat.le_succ_of_le hℓ) m x' u) i) ∧
      (∀ m ξ y, W'.ev (SFT.Orbit.Tgt ι) hℓ m y (E m ξ) = W'.ev (SFT.Orbit.Tgt ι) hℓ m y (E m (ξ.1, 0)) + W'.ev (SFT.Orbit.Tgt ι) hℓ m y (E m (0, ξ.2))) ∧
      (∀ m ξ (p : ℝ × ℝ) (hp : 0 ≤ p.1) i, (vecE ι).symm (W'.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar φ p) (E m (ξ, 0))) i =
        κ (expPolar p) * fnC (Ici 0) (SFT.Orbit.modP ℓ δ h0.le hmono) (m := m) (show 2 ≤ ℓ + m by omega) (ξ i) (⟨p.1, hp⟩, (p.2 : S1))) ∧
      (∀ m ξ (p : ℝ × ℝ) (hp : 0 ≤ p.1) i, (vecE ι).symm (W'.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar φ' p) (E m (0, ξ))) i =
        κ' (expPolar p) * fnC (Iic 0) (SFT.Orbit.modN ℓ δ h0.le hmono) (m := m) (show 2 ≤ ℓ + m by omega) (ξ i) (⟨-p.1, neg_nonpos.2 hp⟩, ((-p.2 : ℝ) : S1))) ∧
      (∀ m ξ y, (y ∈ φ.source → 1 ≤ ‖φ y‖ ∨ φ y = 0) → W'.ev (SFT.Orbit.Tgt ι) hℓ m y (E m (ξ, 0)) = 0) ∧
      (∀ m ξ y, (y ∈ φ'.source → 1 ≤ ‖φ' y‖ ∨ φ' y = 0) → W'.ev (SFT.Orbit.Tgt ι) hℓ m y (E m (0, ξ)) = 0) ∧
      ∀ {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] (N : NeckData (P × (Option ι → ℝ)) (Option ι) κ₀) (Dx Dy : CRData (P × (Option ι → ℝ)) ι) {O : Set P},
        IsOpen O → (∀ v ∈ O, ∀ c, (v, c) ∈ N.D) →
        IsScSmooth (E := (ScBanach.const P).prod (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (Nat.le_succ_of_le hℓ))) (F := W'.sp (SFT.Orbit.Tgt ι) ℓ hℓ) (O ×ˢ univ)
          fun y => E 0 (N.crSec Dx Dy hℓ δ h0 hmono hβ ((y.1, (R 0 y.2).1), (R 0 y.2).2)) := by
  have hℓ1 : 2 ≤ ℓ + 1 := Nat.le_succ_of_le hℓ
  obtain ⟨ρ, r1⟩ := exists_resOp (M := SFT.Orbit.modP (ℓ + 1) δ h0.le hmono) h isSide_pos (fun m => show 2 ≤ ℓ + 1 + m by omega) (vecE ι).symm hℓ1 hx
    (fun m => le_rfl) fun m => (hw m).1
  obtain ⟨ρ', r2⟩ := exists_resOp (M := SFT.Orbit.modN (ℓ + 1) δ h0.le hmono) h' isSide_neg (fun m => show 2 ≤ ℓ + 1 + m by omega) (vecE ι).symm hℓ1 hx'
    (fun m => le_rfl) fun m => (hw m).2
  obtain ⟨η, e1, e2⟩ := exists_extOp (M := SFT.Orbit.modP ℓ δ h0.le hmono) g isSide_pos (fun m => show 2 ≤ ℓ + m by omega) (vecE ι).symm hℓ hκ
    (fun m => le_rfl) fun m => (hw' m).1
  obtain ⟨η', e3, e4⟩ := exists_extOp (M := SFT.Orbit.modN ℓ δ h0.le hmono) g' isSide_neg (fun m => show 2 ≤ ℓ + m by omega) (vecE ι).symm hℓ hκ'
    (fun m => le_rfl) fun m => (hw' m).2
  let R : ScOperator (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) hℓ1) ((ScBanach.const (Option ι → ℝ)).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) :=
    pairOp { lvl := fun m => (vecE ι).symm.toContinuousLinearMap.comp (W.ev (SFT.Orbit.Tgt ι) hℓ1 m x)
             incl_comm := fun m v => congrArg (vecE ι).symm ((evOp W (SFT.Orbit.Tgt ι) hℓ1 x).incl_comm m v) } (pairOp ρ ρ')
  let E : ScOperator (pairSc ℓ δ h0.le hmono (Option ι)) (W'.sp (SFT.Orbit.Tgt ι) ℓ hℓ) :=
    η.comp (ScBanach.prodFstOp _ _) + η'.comp (ScBanach.prodSndOp _ _)
  have hE : ∀ m ξ, E m ξ = η m ξ.1 + η' m ξ.2 := fun m ξ => rfl
  have hE1 : ∀ m ξ, E m (ξ, 0) = η m ξ := fun m ξ => by rw [hE, map_zero, add_zero]
  have hE2 : ∀ m ξ, E m (0, ξ) = η' m ξ := fun m ξ => by rw [hE, map_zero, zero_add]
  refine ⟨R, E, fun m u => rfl, fun m u i s t => ?_, fun m u i s t => ?_, fun m ξ y => ?_, fun m ξ p hp i => ?_, fun m ξ p hp i => ?_,
    fun m ξ y hy => ?_, fun m ξ y hy => ?_, fun N Dx Dy O hO hON => ?_⟩
  · have := r1 m u i s t
    simp only [one_mul] at this
    exact this
  · have := r2 m u i s t
    simp only [neg_mul, one_mul] at this
    exact this
  · rw [hE1, hE2, hE, map_add]
  · rw [hE1]
    have := e1 m ξ p hp i
    simpa only [one_mul] using this
  · rw [hE2]
    have := e3 m ξ p hp i
    simpa only [neg_mul, one_mul] using this
  · rw [hE1]; exact e2 m ξ y hy
  · rw [hE2]; exact e4 m ξ y hy
  · let Z := (ScBanach.const P).prod (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) hℓ1)
    have hd : IsScDomain Z (O ×ˢ univ) := SFT.Orbit.isScDomain_of_isOpen (hO.prod isOpen_univ)
    have f1 := (fstSc (ScBanach.const P) (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) hℓ1)).isScSmooth hd
    have f2 := (R.comp (ScBanach.prodSndOp (ScBanach.const P) (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) hℓ1))).isScSmooth hd
    have f3 := IsScSmooth.comp hd (isScDomain_univ _) ((fstSc (ScBanach.const (Option ι → ℝ)) (pairSc (ℓ + 1) δ h0.le hmono (Option ι))).isScSmooth
      (isScDomain_univ _)) f2 fun _ _ => mem_univ _
    have f4 := IsScSmooth.comp hd (isScDomain_univ _) ((sndSc (ScBanach.const (Option ι → ℝ)) (pairSc (ℓ + 1) δ h0.le hmono (Option ι))).isScSmooth
      (isScDomain_univ _)) f2 fun _ _ => mem_univ _
    have f5 : IsScSmooth (E := Z) (F := ScBanach.const (P × (Option ι → ℝ))) (O ×ˢ univ) fun y => (y.1, (R 0 y.2).1) := by
      refine IsScSmooth.of_contDiffOn_finiteDimensional hd (ContDiff.contDiffOn ?_)
      exact contDiff_fst.prodMk (((vecE ι).symm.contDiff.comp (W.ev (SFT.Orbit.Tgt ι) hℓ1 0 x).contDiff).comp contDiff_snd)
    have f6 := IsScSmooth.comp hd (SFT.Orbit.isScDomain_of_isOpen (N.isOpen_D.prod isOpen_univ)) (N.isScSmooth_crSec Dx Dy hℓ δ h0 hmono hβ)
      (f5.scPair hd f4) fun y hy => ⟨hON _ hy.1 _, mem_univ _⟩
    exact IsScSmooth.comp hd (isScDomain_univ _) (E.isScSmooth (isScDomain_univ _)) f6 fun _ _ => mem_univ _

end EndSystem

end SFT
