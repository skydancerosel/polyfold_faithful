import GWMemoir.P1NN66
import GWMemoir.P1NN16
import GWMemoir.SaSpliceOps

/-!
# The target change in the neck on the blocks of a ghost-bubble chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the node pairs
`(c, [u⁺], [u⁻])` on `ℝ^± × S¹`, Theorem 2.49) and §3.1 (p. 66: the neck blocks), for the
transitions between two ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17,
Prop 3.12, Thm 3.13).

The adjusted target change `Ξ` of `GWMemoir.P1NN65` acts on node pairs in `ℝ²` given by
whole-cylinder representatives `ξ = (c, u, v)`, coordinate by coordinate in `Fin 2`, with a
smooth `G : ℝ² → ℝ²`.  The blocks of the sections along `u₀` (`blocks`, `GWMemoir.SectionSpaces`)
carry the coordinates `Fin p1mcN` of the basis `Module.finBasis ℝ E2` (`crd`, `ncAny_vec`).
This file connects the two.

* `p1nexCast : Fin 2 ≃ Fin p1mcN`; **`p1nexG`**: the reading `y ↦ (crd_k G(Σ y_l b_l))_k` of a
  map `G : E₂ → E₂` in these coordinates, `C^∞` with `G` (`contDiff_p1nexG`), with
  `p1nexG G (p1nexC v) = p1nexC (G v)` (`p1nexG_C`).
* **`p1nexGm gf`**: the real Möbius change of the target, `φ₂ ∘ g ∘ φ₂⁻¹` extended smoothly from
  the disc `|φ₂| ≤ 1/2` (`GWMemoir.p1nnGExt`), in block coordinates; **`contDiff_p1nexGm`** and
  **`p1nexGm_C`**; the hypotheses hold for `g = M_{c'}⁻¹ M_c` with `c' = c`
  (`p1nex_mobG_witness`) and for `c'` near `c` (`GWMemoir.p1nn_mobG_nhds`).
* **`p1nexNB`**: the sc-operator from the blocks to the node pairs on the whole cylinder,
  `x ↦ (c_{x,k}, w_{x,k}, w_{y,k}(−s, −t))_k` at the two nodal points `inl e₂`, `inr e₂`;
  **`p1nex_Qrep_NB`**: its classes on `ℝ^± × S¹` are the node pairs `nodePairE` of the splicing
  (`Glue249.Qrep`).
* **`p1nexXiB`**, **`p1nex_isScSmooth_XiB`**: `(a, x) ↦ Ξ(a, NB x + b)` for a smooth point `b`
  (the background, the reading of `u₀` near the node) is sc-smooth on `{|a| < 1/2} × blocks`;
  at `a = 0` it is the sidewise target change (`p1nexXiB_zero`).
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

open Neck

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Block coordinates -/

section Coord

/-- `Fin 2 ≃ Fin (dim ℝ²)`. -/
def p1nexCast : Fin 2 ≃ Fin p1mcN := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm

/-- The block coordinates of a vector of `E₂`, indexed by `Fin 2`. -/
def p1nexC (v : E2) : Fin 2 → ℝ := fun i => crd (p1nexCast i) v

/-- The vector with block coordinates `y`. -/
def p1nexV (y : Fin 2 → ℝ) : E2 := ncAny_vec fun l => y (p1nexCast.symm l)

lemma contDiff_p1nexV : ContDiff ℝ ∞ p1nexV :=
  contDiff_ncAny_vec.comp (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (p1nexCast.symm l))

lemma contDiff_p1nexC : ContDiff ℝ ∞ p1nexC :=
  contDiff_pi.2 fun i => (crdL (E := E2) (p1nexCast i)).contDiff

lemma p1nexV_C (v : E2) : p1nexV (p1nexC v) = v := by
  simp only [p1nexV, p1nexC, Equiv.apply_symm_apply, ncAny_vec, crd, Module.Basis.coord_apply]
  exact (Module.finBasis ℝ E2).sum_repr v

lemma p1nexC_V (y : Fin 2 → ℝ) : p1nexC (p1nexV y) = y := by
  funext i
  simp only [p1nexC, p1nexV]
  rw [p1mc_crd_vec, Equiv.symm_apply_apply]

/-- **The reading of `G : E₂ → E₂` in the block coordinates.** -/
def p1nexG (G : E2 → E2) (y : Fin 2 → ℝ) : Fin 2 → ℝ := p1nexC (G (p1nexV y))

theorem contDiff_p1nexG {G : E2 → E2} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (p1nexG G) :=
  contDiff_p1nexC.comp (hG.comp contDiff_p1nexV)

theorem p1nexG_C (G : E2 → E2) (v : E2) : p1nexG G (p1nexC v) = p1nexC (G v) := by
  rw [p1nexG, p1nexV_C]

/-- **The real Möbius change of the target in block coordinates**: `φ₂ ∘ g ∘ φ₂⁻¹`, extended
from the disc `|φ₂| ≤ 1/2` (`GWMemoir.p1nnGExt`). -/
def p1nexGm (gf : S2 → S2) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  p1nexG fun v => p1nnGExt gf 0 (0, v)

/-- **The real Möbius change is `C^∞`** when `g` is smooth and maps the disc `|φ₂| < 1` into the
domain of `φ₂`. -/
theorem contDiff_p1nexGm {gf : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf)
    (hg : ∀ v : E2, ‖v‖ < 1 → gf ((φ₂).symm v) ∈ (φ₂).source) : ContDiff ℝ ∞ (p1nexGm gf) :=
  contDiff_p1nexG ((contDiff_p1nnGExt hgs hg 0).comp (contDiff_const.prodMk contDiff_id))

/-- **On the disc `|φ₂| ≤ 1/2` it is the chart reading of `g`.** -/
theorem p1nexGm_C (gf : S2 → S2) {v : E2} (hv : ‖v‖ ≤ 1 / 2) :
    p1nexGm gf (p1nexC v) = p1nexC (φ₂ (gf ((φ₂).symm v))) := by
  rw [p1nexGm, p1nexG_C, p1nnGExt_eq _ hv]
  rfl

/-- **Witness**: for `c' = c` the map `g = M_{c'}⁻¹ M_c` satisfies the hypotheses. -/
theorem p1nex_mobG_witness (c : p1Conf3) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1MobInv c ∘ p1Mob c) ∧
      ∀ v : E2, ‖v‖ < 1 → (p1MobInv c ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source := by
  refine ⟨?_, p1nn_mobG_witness c⟩
  have e : p1MobInv c ∘ p1Mob c = id := funext fun y => p1MobInv_p1Mob c y
  rw [e]
  exact contMDiff_id

end Coord

/-! ## 2. The node blocks as node pairs on the whole cylinder -/

section Blocks

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- One coordinate of the node blocks on level `m`: `(c_{x,k}, w_{x,k}, w_{y,k}(−s, −t))`. -/
def p1nexNB1 (m : ℕ) (k : Fin p1mcN) : (blocks A δ h0 hmono) m →L[ℝ] (p1ndtE1 δ h0 hmono) m :=
  (neckCL δ h0 hmono m (glNodeX A, k)).prod ((neckWL δ h0 hmono m (glNodeX A, k)).prod
    ((reflH 0 0).comp (neckWL δ h0 hmono m (glNodeY A, k))))

lemma p1nexNB1_incl (m : ℕ) (k : Fin p1mcN) (x : (blocks A δ h0 hmono) (m + 1)) :
    (p1ndtE1 δ h0 hmono).incl m (p1nexNB1 δ h0 hmono (m + 1) k x) =
      p1nexNB1 δ h0 hmono m k ((blocks A δ h0 hmono).incl m x) :=
  Prod.ext rfl (Prod.ext (valCLM_injective rfl) (valCLM_injective rfl))

/-- **The node blocks as node pairs on the whole cylinder**, coordinates `Fin 2`. -/
def p1nexNB : ScOperator (blocks A δ h0 hmono) (p1ndtD2 δ h0 hmono) where
  lvl m := (p1nexNB1 δ h0 hmono m (p1nexCast 0)).prod (p1nexNB1 δ h0 hmono m (p1nexCast 1))
  incl_comm m x := Prod.ext (p1nexNB1_incl δ h0 hmono m _ x) (p1nexNB1_incl δ h0 hmono m _ x)

lemma p1nexNB_fst (m : ℕ) (x : (blocks A δ h0 hmono) m) :
    (p1nexNB δ h0 hmono m x).1 = p1nexNB1 δ h0 hmono m (p1nexCast 0) x := rfl

lemma p1nexNB_snd (m : ℕ) (x : (blocks A δ h0 hmono) m) :
    (p1nexNB δ h0 hmono m x).2 = p1nexNB1 δ h0 hmono m (p1nexCast 1) x := rfl

/-- **The classes of the whole-cylinder node pairs are the node pairs of the splicing**:
`Qrep (c_{x,k}, w_{x,k}, w_{y,k}(−·)) = P_k x` (`nodePairE`). -/
theorem p1nex_Qrep_NB1 (m : ℕ) (k : Fin p1mcN) (x : (blocks A δ h0 hmono) m) :
    Glue249.Qrep δ h0 hmono m (p1nexNB1 δ h0 hmono m k x) = nodePairE δ h0 hmono m k x := by
  change Glue249.Qrep δ h0 hmono m (neckCL δ h0 hmono m (glNodeX A, k) x,
    (neckWL δ h0 hmono m (glNodeX A, k) x, reflH 0 0 (neckWL δ h0 hmono m (glNodeY A, k) x))) = _
  rw [Glue249.Qrep_apply]
  rfl

/-- The same for the two coordinates of `p1nexNB`. -/
theorem p1nex_Qrep_NB (m : ℕ) (x : (blocks A δ h0 hmono) m) (i : Fin 2) :
    Glue249.Qrep δ h0 hmono m
        (p1ndtV (p1nexNB δ h0 hmono m x).1 (p1nexNB δ h0 hmono m x).2 i) =
      nodePairE δ h0 hmono m (p1nexCast i) x := by
  fin_cases i
  · exact p1nex_Qrep_NB1 δ h0 hmono m _ x
  · exact p1nex_Qrep_NB1 δ h0 hmono m _ x

end Blocks

/-! ## 3. The adjusted target change on the blocks -/

section XiB

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
  (b : (p1ndtD2 δ h0 hmono) 0)

/-- The domain `{|a| < 1/2} × blocks`. -/
abbrev p1nexDom : Set (((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0) :=
  famDom (blocks A δ h0 hmono) p1ndtBall

/-- **The adjusted target change on the blocks**: `(a, x) ↦ Ξ(a, NB x + b)`, `b` a given node
pair (the background: the reading of the centre near the node). -/
def p1nexXiB (p : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0) : (p1ndtD2 δ h0 hmono) 0 :=
  p1ndtXi hG hβ δ h0 hmono hW (p.1, p1nexNB δ h0 hmono 0 p.2 + b)

/-- **`(a, x) ↦ Ξ(a, NB x + b)` is sc-smooth** on `{|a| < 1/2} × blocks`, across `a = 0`, for
a smooth point `b`. -/
theorem p1nex_isScSmooth_XiB (hb : b ∈ (p1ndtD2 δ h0 hmono).smooth) :
    IsScSmooth (p1nexDom (A := A) δ h0 hmono) (p1nexXiB hG hβ δ h0 hmono hW b) := by
  have hDom := isScDomain_famDom (X := blocks A δ h0 hmono) p1ndt_isOpen_ball
  have hDom2 := isScDomain_famDom (X := p1ndtD2 δ h0 hmono) p1ndt_isOpen_ball
  have hfst : IsScSmooth (p1nexDom (A := A) δ h0 hmono)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) (blocks A δ h0 hmono)) 0) :=
    (ScBanach.prodFstOp _ _).isScSmooth hDom
  have hNB : IsScSmooth (p1nexDom (A := A) δ h0 hmono)
      (fun p : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 => p1nexNB δ h0 hmono 0 p.2) :=
    ((p1nexNB δ h0 hmono).comp (ScBanach.prodSndOp _ _)).isScSmooth hDom
  have hc : IsScSmooth (p1nexDom (A := A) δ h0 hmono)
      (fun _ : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 => b) := by
    refine IsScSmooth.of_contDiffOn_levels hDom
      (fun m _ _ => (p1ndtD2 δ h0 hmono).mem_smooth_iff.1 hb m) fun m => ?_
    obtain ⟨y, hy⟩ := (p1ndtD2 δ h0 hmono).mem_smooth_iff.1 hb m
    exact contDiffOn_const.congr fun z _ => levelMap_eq_of_toBase_eq hy
  have hin := hfst.scPair hDom (hNB.add hDom hc)
  exact (p1ndt_isScSmooth_Xi hG hβ δ h0 hmono hW).comp hDom hDom2 hin fun p hp => hp

/-- **At `a = 0`** it is the sidewise target change of `NB x + b`. -/
theorem p1nexXiB_zero (x : (blocks A δ h0 hmono) 0) :
    p1nexXiB hG hβ δ h0 hmono hW b ((0 : ℂ), x) =
      p1ndtS hG δ h0 hmono (p1nexNB δ h0 hmono 0 x + b) :=
  p1ndt_Xi_zero hG hβ δ h0 hmono hW _

end XiB

/-! ## 4. Witness -/

/-- **The hypotheses are satisfiable**: the nodal weights (`κ = 1`, `D = π`), the Möbius change
for `c' = c` (the identity of `S²`, `p1nex_mobG_witness`), the standard cut-off, the background
`b = 0`; then `(a, x) ↦ Ξ(a, NB x)` is sc-smooth. -/
theorem p1nex_isScSmooth_XiB_witness (c : p1Conf3)
    (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) :
    IsScSmooth (p1nexDom (A := A) nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (p1nexXiB (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
        isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        p1ndtWt_nodeWeights 0) :=
  p1nex_isScSmooth_XiB _ _ _ _ _ _ _
    ((p1ndtD2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1).mem_smooth_iff.2
      fun _ => ⟨0, map_zero _⟩)

end GWMemoir
