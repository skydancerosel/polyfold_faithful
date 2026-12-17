import GWMemoir.P1CornerCoord
import GWMemoir.P1NMarkSa
import GWMemoir.NTDomInst
import GWMemoir.NodeTwoSurf
import GWMemoir.GwIsoAut

/-!
# The domains of the corner charts, with five marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14), Definition 3.1 (stabilization, p. 63) and Proposition 3.12 (p. 69), for the
corner charts of `M̄₀,₃(ℙ¹, 1)`.  The nodal domain is the chain `chain3` of three spheres
`A – B – C`: `A` carries the stabilization points `σ₁ = e₀`, `σ₂ = e₁`, the ghost `B` the marked
point `z_k = e₀`, the ghost `C` the marked points `z_i = e₀`, `z_j = e₁`; the node `A ∼ B` joins
`e₂ ∈ A` with `e₂ ∈ B`, the node `B ∼ C` joins `-e₂ ∈ B` with `e₂ ∈ C`.  The marked points are
ordered `(σ₁, σ₂, z_k, z_i, z_j)`.  With `c_i = c(a_i)` (`nodeSa_c`) and `χ = nodeU_chart`:

* type `00`: `chain3.X` (`p1CDom00`);
* type `10` (the node `A ∼ B` glued at `a₁`): `twoSpheres` with the points
  `inl χ⁻¹(1/c₁), inl χ⁻¹(i/c₁), inl e₀, inr e₀, inr e₁` (`p1CDom10`).  The first sphere is
  `S_{a₁}` read in `σ_B` through `Ψ_{a₁}` (`nodeTwo_Psi`), which sends `-e₂ ∈ B` to `e₂`: the
  node `B ∼ C` stays at `inl e₂ ∼ inr e₂` (`p1cd10_nodeTwo`);
* type `01` (the node `B ∼ C` glued at `a₂`): `twoSpheres` with the points
  `inl e₀, inl e₁, inr e₀, inr χ⁻¹(1/c₂), inr χ⁻¹(i/c₂)` (`p1CDom01`).  The second sphere is the
  one-node model of `B ∼ C` (`B` turned by the half-turn `r = ntFlip`, `r(-e₂) = e₂`), read
  through the inversion `R : χ ↦ 1/χ` (`gwIso_R`), which keeps the node `A ∼ B` at `e₂`
  (`p1cd01_ghost`);
* type `11` (both nodes glued): the sphere `(S², j)` with the points
  `χ⁻¹(1/c₁), χ⁻¹(i/c₁), χ⁻¹(1), χ⁻¹(c₂), χ⁻¹(-i c₂)`, built on `p1nmSph`; these are the images
  under `Φ_{(a₁, a₂)}` (`nodeTwo_Phi`) of `e₀, e₁ ∈ A`, `e₀ ∈ B`, `e₀, e₁ ∈ C`
  (`p1cd11_nodeTwo`).

The radius is `1/2`: all four types are defined for `0 < |a_i| < 1/2`, where `|c(a_i)| < 1/4`.

## Main results

* `p1CDom00`, `p1CDom10`, `p1CDom01`, `p1CDom11` (and `p1CDom10c`, `p1CDom01c`, `p1CDom11c`
  over the constants `c` with `0 < |c| < 1`, `P1cdPar`);
* **`p1cd00_not_unstable`**, **`p1cd10_not_unstable`**, **`p1cd01_not_unstable`**,
  **`p1cd11_not_unstable`**: no component is unstable;
* the forgetful labels `p1cdLab τ = chain3Lab ∘ τ`, the corner label `p1cdTau s` (`z_k` carries
  the label `s`), the forgetful domains `p1CDom00F` (`= chain3Dom τ`), `p1CDom10F`,
  `p1CDom01F`, `p1CDom11F`;
* **`p1cd10_cr`**, **`p1cd01_cr`**, **`p1cd11_cr1`**, **`p1cd11_cr2`**: the cross-ratios of the
  special points are `p1cco_X10 c₁`, `p1cco_X01 c₂`, `p1cco_X1 c₁ c₂`, `p1cco_X2 c₁ c₂`;
* `p1cd10_nodeTwo`, `p1cd01_ghost`, `p1cd11_nodeTwo`: the points are those of the glued
  surfaces of `GWMemoir.NodeTwoSurf` and `GWMemoir.NodeSaSphere`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Points of `S²` in the coordinate `χ` -/

/-- `χ⁻¹(1/c)`. -/
def p1cdP (c : ℂ) : S2 := nodeU_chart.symm (1 / c)

/-- `χ⁻¹(i/c)`. -/
def p1cdQ (c : ℂ) : S2 := nodeU_chart.symm (Complex.I / c)

lemma p1cd_chi_symm_inj {z z' : ℂ} (h : nodeU_chart.symm z = nodeU_chart.symm z') : z = z' := by
  rw [← nodeSa_chi_chi_symm z, h, nodeSa_chi_chi_symm]

lemma p1cd_chi_symm_ne {z z' : ℂ} (h : z ≠ z') : nodeU_chart.symm z ≠ nodeU_chart.symm z' :=
  fun e => h (p1cd_chi_symm_inj e)

lemma p1cd_chi_pt0 : nodeU_chart (pt 0) = 1 := nodeU_chart_pt0

lemma p1cd_chi_pt2 : nodeU_chart (pt 2) = 0 := holChart_neg_pt2

lemma p1cd_pt0_eq : pt 0 = nodeU_chart.symm 1 := nodeSa_chi_symm_one.symm

lemma p1cd_pt1_eq : pt 1 = nodeU_chart.symm Complex.I := nodeSa_chi_symm_I.symm

lemma p1cd_pt2_eq : pt 2 = nodeU_chart.symm 0 := nodeSa_chi_symm_zero.symm

lemma p1cd_chi_symm_ne_pt2 {z : ℂ} (h : z ≠ 0) : nodeU_chart.symm z ≠ pt 2 := by
  rw [p1cd_pt2_eq]; exact p1cd_chi_symm_ne h

/-- `σ(χ⁻¹ z) = 1/z` for `z ≠ 0`. -/
lemma p1cd_sig_chi_symm {z : ℂ} (hz : z ≠ 0) : sig (nodeU_chart.symm z) = z⁻¹ := by
  rw [nodeSa_sig_eq_inv (nodeSa_chi_symm_ne z) (p1cd_chi_symm_ne_pt2 hz), nodeSa_chi_chi_symm]

lemma p1cd_pt01 : pt 0 ≠ pt 1 := fun e => absurd (pt_injective e) (by decide)

lemma p1cd_pt02 : pt 0 ≠ pt 2 := pt0_ne_pt2

lemma p1cd_pt12 : pt 1 ≠ pt 2 := fun e => absurd (pt_injective e) (by decide)

/-! ## 2. The gluing constants -/

/-- **The admissible gluing constants**: `0 < |c| < 1`. -/
structure P1cdPar (c : ℂ) : Prop where
  ne0 : c ≠ 0
  lt1 : ‖c‖ < 1

namespace P1cdPar

variable {c : ℂ} (hc : P1cdPar c)
include hc

lemma ne1 : c ≠ 1 := p1tco_ne_one hc.lt1

lemma neI : c ≠ Complex.I := p1tco_ne_I hc.lt1

lemma inv_ne0 : 1 / c ≠ 0 := one_div_ne_zero hc.ne0

lemma I_div_ne0 : Complex.I / c ≠ 0 := div_ne_zero Complex.I_ne_zero hc.ne0

lemma inv_ne1 : 1 / c ≠ 1 := fun h => hc.ne1 (by rw [div_eq_one_iff_eq hc.ne0] at h; exact h.symm)

lemma I_div_neI : Complex.I / c ≠ 1 :=
  fun h => hc.neI (by rw [div_eq_one_iff_eq hc.ne0] at h; exact h.symm)

lemma inv_ne_I_div : 1 / c ≠ Complex.I / c := fun h => by
  have := congrArg Complex.re ((div_left_inj' hc.ne0).1 h)
  simp at this

lemma P_ne_Q : p1cdP c ≠ p1cdQ c := p1cd_chi_symm_ne hc.inv_ne_I_div

lemma P_ne_pt0 : p1cdP c ≠ pt 0 := by rw [p1cd_pt0_eq]; exact p1cd_chi_symm_ne hc.inv_ne1

lemma Q_ne_pt0 : p1cdQ c ≠ pt 0 := by rw [p1cd_pt0_eq]; exact p1cd_chi_symm_ne hc.I_div_neI

lemma P_ne_pt2 : p1cdP c ≠ pt 2 := p1cd_chi_symm_ne_pt2 hc.inv_ne0

lemma Q_ne_pt2 : p1cdQ c ≠ pt 2 := p1cd_chi_symm_ne_pt2 hc.I_div_ne0

end P1cdPar

/-- **The constants `c(a)` of the gluing parameters `0 < |a| < 1/2` are admissible**
(`|c(a)| < 1/4`). -/
theorem p1cdPar_c {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : P1cdPar (nodeSa_c a) :=
  ⟨nodeSa_c_ne_zero a, (nodeSa_norm_c_lt ha0 ha).trans (by norm_num)⟩

/-- **Witness**: `a = 1/4` and `a = 1/8` are admissible gluing parameters. -/
theorem p1cd_witness : P1cdPar (nodeSa_c (1 / 4)) ∧ P1cdPar (nodeSa_c (1 / 8)) :=
  ⟨p1cdPar_c (by norm_num) (by rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num),
    p1cdPar_c (by norm_num) (by rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num)⟩

/-- `σ(χ⁻¹(1/c)) = c`. -/
lemma p1cd_sig_P {c : ℂ} (hc : c ≠ 0) : sig (p1cdP c) = c := by
  rw [p1cdP, p1cd_sig_chi_symm (one_div_ne_zero hc), one_div, inv_inv]

/-- `σ(χ⁻¹(i/c)) = -i c`. -/
lemma p1cd_sig_Q {c : ℂ} (hc : c ≠ 0) : sig (p1cdQ c) = -Complex.I * c := by
  rw [p1cdQ, p1cd_sig_chi_symm (div_ne_zero Complex.I_ne_zero hc), inv_div]
  field_simp
  rw [Complex.I_sq]; norm_num

/-! ## 3. Type `00`: the chain of three spheres -/

/-- **The domain of type `00`**: the chain of three spheres with its five marked points
`(σ₁, σ₂, z_k, z_i, z_j) = (e₀, e₁ ∈ A, e₀ ∈ B, e₀, e₁ ∈ C)`. -/
abbrev p1CDom00 : NodalSurface 5 := chain3.X

lemma p1cd00_marked (i : Fin 5) :
    p1CDom00.marked i = NTSph.comp 2 (chain3V i) (pt (chain3Z i)) := rfl

lemma p1cd_comp_mem_cc (v : Fin 3) (z z' : S2) :
    (NTSph.comp 2 v z' : chain3.X.S) ∈ connectedComponent (NTSph.comp 2 v z : chain3.X.S) :=
  (isConnected_range (NTSph.continuous_comp 2 v)).isPreconnected.subset_connectedComponent
    ⟨z, rfl⟩ ⟨z', rfl⟩

lemma p1cd_comp_ne {v : Fin 3} {z z' : S2} (h : z ≠ z') :
    (NTSph.comp 2 v z : chain3.X.S) ≠ NTSph.comp 2 v z' := fun e => h (NTSph.comp_inj.1 e).2

lemma p1cd00_node0 : s(NTSph.comp 2 0 (pt 2), NTSph.comp 2 1 (pt 2)) ∈ chain3.X.nodes := by
  rw [chain3_nodes]; exact Set.mem_insert _ _

lemma p1cd00_node1 : s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) ∈ chain3.X.nodes := by
  rw [chain3_nodes]; exact Set.mem_insert_of_mem _ rfl

/-- **No component of the domain of type `00` is unstable**: `A` carries `e₀, e₁` and the node
`e₂`, `B` carries `e₀` and the nodes `±e₂`, `C` carries `e₀, e₁` and the node `e₂`. -/
theorem p1cd00_not_unstable (x : p1CDom00.S) : ¬ p1CDom00.IsUnstableComponent x := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) x
  have hf := p1CDom00.special_finite
  have hn01 : pt 0 ≠ -pt 2 := pt_ne_neg 0
  have hn2 : pt 2 ≠ -pt 2 := pt_ne_neg 2
  fin_cases v
  · exact p1CDom00.not_unstable_of_three hf _ (NTSph.comp 2 0 (pt 0)) (NTSph.comp 2 0 (pt 1))
      (NTSph.comp 2 0 (pt 2)) (p1cd_comp_ne p1cd_pt01) (p1cd_comp_ne p1cd_pt02)
      (p1cd_comp_ne p1cd_pt12) ⟨Or.inl ⟨0, rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inl ⟨1, rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inr ⟨_, p1cd00_node0, Sym2.mem_mk_left _ _⟩, p1cd_comp_mem_cc _ _ _⟩
  · exact p1CDom00.not_unstable_of_three hf _ (NTSph.comp 2 1 (pt 0)) (NTSph.comp 2 1 (pt 2))
      (NTSph.comp 2 1 (-pt 2)) (p1cd_comp_ne p1cd_pt02) (p1cd_comp_ne hn01)
      (p1cd_comp_ne hn2) ⟨Or.inl ⟨2, rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inr ⟨_, p1cd00_node0, Sym2.mem_mk_right _ _⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inr ⟨_, p1cd00_node1, Sym2.mem_mk_left _ _⟩, p1cd_comp_mem_cc _ _ _⟩
  · exact p1CDom00.not_unstable_of_three hf _ (NTSph.comp 2 2 (pt 0)) (NTSph.comp 2 2 (pt 1))
      (NTSph.comp 2 2 (pt 2)) (p1cd_comp_ne p1cd_pt01) (p1cd_comp_ne p1cd_pt02)
      (p1cd_comp_ne p1cd_pt12) ⟨Or.inl ⟨3, rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inl ⟨4, rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inr ⟨_, p1cd00_node1, Sym2.mem_mk_right _ _⟩, p1cd_comp_mem_cc _ _ _⟩

/-! ## 4. Type `10`: the node `A ∼ B` glued -/

/-- The marking of type `10`: `inl χ⁻¹(1/c), inl χ⁻¹(i/c), inl e₀, inr e₀, inr e₁`. -/
def p1cdZ10 (c : ℂ) : Fin 5 → S22 :=
  ![Sum.inl (p1cdP c), Sum.inl (p1cdQ c), Sum.inl (pt 0), Sum.inr (pt 0), Sum.inr (pt 1)]

theorem p1cdZ10_injective {c : ℂ} (hc : P1cdPar c) : Injective (p1cdZ10 c) := by
  have h1 := hc.P_ne_Q; have h2 := hc.P_ne_pt0; have h3 := hc.Q_ne_pt0
  have h4 := p1cd_pt01
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [p1cdZ10, eq_comm]

theorem p1cdZ10_not_nodal {c : ℂ} (hc : P1cdPar c) :
    ∀ i, ∀ p ∈ twoSpheres.nodes, p1cdZ10 c i ∉ p := by
  intro i
  rw [p1nm_notMem_node_iff]
  have h1 := hc.P_ne_pt2; have h2 := hc.Q_ne_pt2; have h3 := p1cd_pt02; have h4 := p1cd_pt12
  fin_cases i <;> simp_all [p1cdZ10]

/-- **The marking of type `10` is admissible**: the second sphere carries `e₀, e₁` and the
node. -/
theorem p1cdAdm10 {c : ℂ} (hc : P1cdPar c) : P1NMarkAdm (p1cdZ10 c) :=
  P1NMarkAdm.of_ghost_two (p1cdZ10_injective hc) (p1cdZ10_not_nodal hc) (i := 3) (j := 4) rfl
    rfl p1cd_pt01 p1cd_pt02 p1cd_pt12

/-- The domain of type `10` over the constant `c`. -/
def p1CDom10c (c : ℂ) (hc : P1cdPar c) : NodalSurface 5 := p1NDomM (p1cdZ10 c) (p1cdAdm10 hc)

/-- **The domain of type `10`**, `0 < |a₁| < 1/2`: `S_{a₁}` (read in `σ_B`) and `C`, joined at
`inl e₂ ∼ inr e₂`, with the points `inl χ⁻¹(1/c₁), inl χ⁻¹(i/c₁), inl e₀, inr e₀, inr e₁`. -/
def p1CDom10 (a₁ : ℂ) (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2) : NodalSurface 5 :=
  p1CDom10c (nodeSa_c a₁) (p1cdPar_c h0 h)

lemma p1cd10_eq (a₁ : ℂ) (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2) :
    p1CDom10 a₁ h0 h = twoSpheres.setMarked (p1cdZ10 (nodeSa_c a₁))
      (p1cdAdm10 (p1cdPar_c h0 h)).inj (p1cdAdm10 (p1cdPar_c h0 h)).not_nodal := rfl

lemma p1cd10c_marked {c : ℂ} (hc : P1cdPar c) (i : Fin 5) :
    (p1CDom10c c hc).marked i = p1cdZ10 c i := rfl

lemma p1cd10c_nodes {c : ℂ} (hc : P1cdPar c) :
    (p1CDom10c c hc).nodes = twoSpheres.nodes := rfl

/-- **No component of the domain of type `10` is unstable.** -/
theorem p1cd10c_not_unstable {c : ℂ} (hc : P1cdPar c) (x : S22) :
    ¬ (p1CDom10c c hc).IsUnstableComponent x := by
  rcases x with y | y
  · exact twoSpheres.setMarked_not_unstable_of_three _ _ _ (Sum.inl y) (Sum.inl (p1cdP c))
      (Sum.inl (pt 0)) (Sum.inl (pt 2)) (fun e => hc.P_ne_pt0 (Sum.inl_injective e))
      (fun e => hc.P_ne_pt2 (Sum.inl_injective e)) (inl_pt_ne (by decide))
      ⟨Or.inl ⟨0, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inl ⟨2, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩, inl_mem_connectedComponent y _⟩
  · exact (p1cdAdm10 hc).ghost y

theorem p1cd10_not_unstable (a₁ : ℂ) (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2) (x : S22) :
    ¬ (p1CDom10 a₁ h0 h).IsUnstableComponent x :=
  p1cd10c_not_unstable _ x

/-! ## 5. Type `01`: the node `B ∼ C` glued -/

/-- The marking of type `01`: `inl e₀, inl e₁, inr e₀, inr χ⁻¹(1/c), inr χ⁻¹(i/c)`. -/
def p1cdZ01 (c : ℂ) : Fin 5 → S22 :=
  ![Sum.inl (pt 0), Sum.inl (pt 1), Sum.inr (pt 0), Sum.inr (p1cdP c), Sum.inr (p1cdQ c)]

theorem p1cdZ01_injective {c : ℂ} (hc : P1cdPar c) : Injective (p1cdZ01 c) := by
  have h1 := hc.P_ne_Q; have h2 := hc.P_ne_pt0; have h3 := hc.Q_ne_pt0
  have h4 := p1cd_pt01
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [p1cdZ01, eq_comm]

theorem p1cdZ01_not_nodal {c : ℂ} (hc : P1cdPar c) :
    ∀ i, ∀ p ∈ twoSpheres.nodes, p1cdZ01 c i ∉ p := by
  intro i
  rw [p1nm_notMem_node_iff]
  have h1 := hc.P_ne_pt2; have h2 := hc.Q_ne_pt2; have h3 := p1cd_pt02; have h4 := p1cd_pt12
  fin_cases i <;> simp_all [p1cdZ01]

/-- **The marking of type `01` is admissible**: the second sphere carries `e₀, χ⁻¹(1/c)` and the
node. -/
theorem p1cdAdm01 {c : ℂ} (hc : P1cdPar c) : P1NMarkAdm (p1cdZ01 c) :=
  P1NMarkAdm.of_ghost_two (p1cdZ01_injective hc) (p1cdZ01_not_nodal hc) (i := 2) (j := 3) rfl
    rfl hc.P_ne_pt0.symm p1cd_pt02 hc.P_ne_pt2

/-- The domain of type `01` over the constant `c`. -/
def p1CDom01c (c : ℂ) (hc : P1cdPar c) : NodalSurface 5 := p1NDomM (p1cdZ01 c) (p1cdAdm01 hc)

/-- **The domain of type `01`**, `0 < |a₂| < 1/2`: `A` and `S_{a₂}` (the one-node model of
`B ∼ C` read through `χ ↦ 1/χ`), joined at `inl e₂ ∼ inr e₂`, with the points
`inl e₀, inl e₁, inr e₀, inr χ⁻¹(1/c₂), inr χ⁻¹(i/c₂)`. -/
def p1CDom01 (a₂ : ℂ) (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) : NodalSurface 5 :=
  p1CDom01c (nodeSa_c a₂) (p1cdPar_c h0 h)

lemma p1cd01_eq (a₂ : ℂ) (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    p1CDom01 a₂ h0 h = twoSpheres.setMarked (p1cdZ01 (nodeSa_c a₂))
      (p1cdAdm01 (p1cdPar_c h0 h)).inj (p1cdAdm01 (p1cdPar_c h0 h)).not_nodal := rfl

lemma p1cd01c_marked {c : ℂ} (hc : P1cdPar c) (i : Fin 5) :
    (p1CDom01c c hc).marked i = p1cdZ01 c i := rfl

lemma p1cd01c_nodes {c : ℂ} (hc : P1cdPar c) :
    (p1CDom01c c hc).nodes = twoSpheres.nodes := rfl

/-- **No component of the domain of type `01` is unstable.** -/
theorem p1cd01c_not_unstable {c : ℂ} (hc : P1cdPar c) (x : S22) :
    ¬ (p1CDom01c c hc).IsUnstableComponent x := by
  rcases x with y | y
  · exact twoSpheres.setMarked_not_unstable_of_three _ _ _ (Sum.inl y) (Sum.inl (pt 0))
      (Sum.inl (pt 1)) (Sum.inl (pt 2)) (inl_pt_ne (by decide)) (inl_pt_ne (by decide))
      (inl_pt_ne (by decide)) ⟨Or.inl ⟨0, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inl ⟨1, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩, inl_mem_connectedComponent y _⟩
  · exact (p1cdAdm01 hc).ghost y

theorem p1cd01_not_unstable (a₂ : ℂ) (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) (x : S22) :
    ¬ (p1CDom01 a₂ h0 h).IsUnstableComponent x :=
  p1cd01c_not_unstable _ x

/-! ## 6. Type `11`: both nodes glued -/

/-- The five points of type `11` in the coordinate `χ`: `1/c₁, i/c₁, 1, c₂, -i c₂`. -/
def p1cdV (c₁ c₂ : ℂ) : Fin 5 → ℂ := ![1 / c₁, Complex.I / c₁, 1, c₂, -Complex.I * c₂]

/-- The five points of type `11` on `S²`. -/
def p1cdW (c₁ c₂ : ℂ) (i : Fin 5) : S2 := nodeU_chart.symm (p1cdV c₁ c₂ i)

lemma p1cd_I_mul_ne_one {c : ℂ} (hc : c ≠ Complex.I) : -Complex.I * c ≠ 1 := fun h =>
  hc (by linear_combination Complex.I * h + c * Complex.I_sq)

theorem p1cdV_injective {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) :
    Injective (p1cdV c₁ c₂) := by
  have hp : ‖c₁ * c₂‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg c₁, norm_nonneg c₂, h₁.lt1, h₂.lt1]
  have hp1 : c₁ * c₂ ≠ 1 := p1tco_ne_one hp
  have hpI : c₁ * c₂ ≠ Complex.I := p1tco_ne_I hp
  have hpm : c₁ * c₂ ≠ -1 := p1tco_ne_of_norm_lt_one hp (by simp)
  have a0 := h₁.ne0; have b0 := h₂.ne0
  have e01 : 1 / c₁ ≠ Complex.I / c₁ := h₁.inv_ne_I_div
  have e02 : 1 / c₁ ≠ 1 := h₁.inv_ne1
  have e03 : 1 / c₁ ≠ c₂ := fun h => hp1 (by field_simp at h; linear_combination -h)
  have e04 : 1 / c₁ ≠ -Complex.I * c₂ := fun h => hpI (by
    field_simp at h; linear_combination (-Complex.I) * h + c₁ * c₂ * Complex.I_sq)
  have e12 : Complex.I / c₁ ≠ 1 := h₁.I_div_neI
  have e13 : Complex.I / c₁ ≠ c₂ := fun h => hpI (by field_simp at h; linear_combination -h)
  have e14 : Complex.I / c₁ ≠ -Complex.I * c₂ := fun h => hpm (by
    field_simp at h
    linear_combination h)
  have e23 : (1 : ℂ) ≠ c₂ := fun h => h₂.ne1 h.symm
  have e24 : (1 : ℂ) ≠ -Complex.I * c₂ := fun h => p1cd_I_mul_ne_one h₂.neI h.symm
  have e34 : c₂ ≠ -Complex.I * c₂ := fun h => by
    have : c₂ * (1 + Complex.I) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact b0 h'
    · exact p1tco_one_add_I_ne h'
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h ‹_›
    | exact absurd h.symm ‹_›

theorem p1cdW_injective {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) :
    Injective (p1cdW c₁ c₂) := fun _ _ h => p1cdV_injective h₁ h₂ (p1cd_chi_symm_inj h)

/-- The domain of type `11` over the constants `(c₁, c₂)`. -/
def p1CDom11c (c₁ c₂ : ℂ) (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) : NodalSurface 5 :=
  p1nmSph (p1cdW c₁ c₂) (p1cdW_injective h₁ h₂)

/-- **The domain of type `11`**, `0 < |a₁|, |a₂| < 1/2`: the sphere `(S², j)` with the points
`χ⁻¹(1/c₁), χ⁻¹(i/c₁), χ⁻¹(1), χ⁻¹(c₂), χ⁻¹(-i c₂)` and no nodes. -/
def p1CDom11 (a₁ a₂ : ℂ) (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2) (h02 : a₂ ≠ 0)
    (h2 : ‖a₂‖ < 1 / 2) : NodalSurface 5 :=
  p1CDom11c (nodeSa_c a₁) (nodeSa_c a₂) (p1cdPar_c h01 h1) (p1cdPar_c h02 h2)

lemma p1cd11c_marked {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) (i : Fin 5) :
    (p1CDom11c c₁ c₂ h₁ h₂).marked i = nodeU_chart.symm (p1cdV c₁ c₂ i) := rfl

lemma p1cd11c_nodes {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) :
    (p1CDom11c c₁ c₂ h₁ h₂).nodes = ∅ := rfl

/-- **The domain of type `11` is stable**: its only component carries five marked points. -/
theorem p1cd11c_not_unstable {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂)
    (x : (p1CDom11c c₁ c₂ h₁ h₂).S) : ¬ (p1CDom11c c₁ c₂ h₁ h₂).IsUnstableComponent x :=
  p1nmSph_not_unstable _ _ (by norm_num) x

theorem p1cd11_not_unstable (a₁ a₂ : ℂ) (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2) (h02 : a₂ ≠ 0)
    (h2 : ‖a₂‖ < 1 / 2) (x : (p1CDom11 a₁ a₂ h01 h1 h02 h2).S) :
    ¬ (p1CDom11 a₁ a₂ h01 h1 h02 h2).IsUnstableComponent x :=
  p1cd11c_not_unstable _ _ x

/-! ## 7. The forgetful labels and the forgetful domains -/

/-- **The forgetful labels**: `σ₁, σ₂` are forgotten, and the label `l` of `z₁, z₂, z₃` is the
point `chain3Lab (τ l)` (`z_i` for `τ l = 0`, `z_j` for `τ l = 1`, `z_k` for `τ l = 2`). -/
def p1cdLab (τ : Equiv.Perm (Fin 3)) : Fin 3 ↪ Fin 5 := τ.toEmbedding.trans chain3Lab

/-- **The corner label `τ_s`**: the label `s` is the point `z_k` of the middle ghost `B`. -/
def p1cdTau (s : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap s 2

lemma p1cdTau_self (s : Fin 3) : p1cdTau s s = 2 := Equiv.swap_apply_left s 2

lemma p1cdLab_apply (τ : Equiv.Perm (Fin 3)) (l : Fin 3) : p1cdLab τ l = chain3Lab (τ l) := rfl

/-- The label `s` of the corner `τ_s` is the point `z_k` (index `2`). -/
lemma p1cdLab_tau_self (s : Fin 3) : p1cdLab (p1cdTau s) s = 2 := by
  rw [p1cdLab_apply, p1cdTau_self]; rfl

/-- The forgetful labels miss `σ₁, σ₂`. -/
lemma p1cdLab_ne_sig (τ : Equiv.Perm (Fin 3)) (l : Fin 3) :
    p1cdLab τ l ≠ 0 ∧ p1cdLab τ l ≠ 1 := by
  rw [p1cdLab_apply]
  generalize τ l = m
  fin_cases m <;> decide

/-- The forgetful domain of type `00`. -/
abbrev p1CDom00F (τ : Equiv.Perm (Fin 3)) : NodalSurface 3 := p1CDom00.forgetMarked (p1cdLab τ)

/-- **The forgetful domain of type `00` is `chain3Dom τ`.** -/
theorem p1cd00F_eq (τ : Equiv.Perm (Fin 3)) : p1CDom00F τ = chain3Dom τ := rfl

/-- The forgetful domain of type `10`. -/
def p1CDom10F (τ : Equiv.Perm (Fin 3)) (a₁ : ℂ) (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2) :
    NodalSurface 3 :=
  (p1CDom10 a₁ h0 h).forgetMarked (p1cdLab τ)

/-- The forgetful domain of type `01`. -/
def p1CDom01F (τ : Equiv.Perm (Fin 3)) (a₂ : ℂ) (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    NodalSurface 3 :=
  (p1CDom01 a₂ h0 h).forgetMarked (p1cdLab τ)

/-- The forgetful domain of type `11`. -/
def p1CDom11F (τ : Equiv.Perm (Fin 3)) (a₁ a₂ : ℂ) (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2)
    (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2) : NodalSurface 3 :=
  (p1CDom11 a₁ a₂ h01 h1 h02 h2).forgetMarked (p1cdLab τ)

lemma p1cd10F_marked (τ : Equiv.Perm (Fin 3)) (a₁ : ℂ) (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2)
    (l : Fin 3) :
    (p1CDom10F τ a₁ h0 h).marked l = p1cdZ10 (nodeSa_c a₁) (chain3Lab (τ l)) := rfl

lemma p1cd01F_marked (τ : Equiv.Perm (Fin 3)) (a₂ : ℂ) (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2)
    (l : Fin 3) :
    (p1CDom01F τ a₂ h0 h).marked l = p1cdZ01 (nodeSa_c a₂) (chain3Lab (τ l)) := rfl

lemma p1cd11F_marked (τ : Equiv.Perm (Fin 3)) (a₁ a₂ : ℂ) (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2)
    (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2) (l : Fin 3) :
    (p1CDom11F τ a₁ a₂ h01 h1 h02 h2).marked l =
      nodeU_chart.symm (p1cdV (nodeSa_c a₁) (nodeSa_c a₂) (chain3Lab (τ l))) := rfl

/-- The labellings of each type are relabellings of one forgetful domain. -/
theorem p1cdF_relabel (X : NodalSurface 5) (τ : Equiv.Perm (Fin 3)) :
    X.forgetMarked (p1cdLab τ) = (X.forgetMarked (p1cdLab 1)).relabelMarked τ := rfl

/-! ## 8. The cross-ratios of the special points -/

/-- **Type `10`**: on the glued sphere, `(σ₁, σ₂, z_k; node B∼C)` read in `χ` is
`(1/c, i/c, 1; 0) = p1cco_X10 c`. -/
theorem p1cd10_cr (c : ℂ) :
    p1cco_cr (nodeU_chart (p1cdP c)) (nodeU_chart (p1cdQ c)) (nodeU_chart (pt 0))
      (nodeU_chart (pt 2)) = p1cco_X10 c := by
  rw [p1cdP, p1cdQ, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm, p1cd_chi_pt0, p1cd_chi_pt2]
  rfl

/-- **Type `01`**: on the glued sphere, `(z_k, node A∼B, z_i; z_j)` read in `σ = 1/χ` is
`(1, ∞, c; -i c) = p1cco_X01 c`. -/
theorem p1cd01_crInf {c : ℂ} (hc : c ≠ 0) :
    p1cco_crInf (sig (pt 0)) (sig (p1cdP c)) (sig (p1cdQ c)) = p1cco_X01 c := by
  rw [nodeSa_sig_pt0, p1cd_sig_P hc, p1cd_sig_Q hc]; rfl

/-- **Type `01`**, read in `χ`: `(z_k, node A∼B, z_i; z_j) = (1, 0, 1/c; i/c) = p1cco_X01 c`. -/
theorem p1cd01_cr {c : ℂ} (hc : c ≠ 0) :
    p1cco_cr (nodeU_chart (pt 0)) (nodeU_chart (pt 2)) (nodeU_chart (p1cdP c))
      (nodeU_chart (p1cdQ c)) = p1cco_X01 c := by
  rw [p1cdP, p1cdQ, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm, p1cd_chi_pt0, p1cd_chi_pt2]
  unfold p1cco_cr p1cco_X01 p1cco_crInf
  by_cases h1 : c = 1
  · subst h1; simp
  have h1' : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h1'' : c - 1 ≠ 0 := sub_ne_zero.2 h1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Type `11`**: `(σ₁, σ₂, z_k; z_i)` read in `χ` is `p1cco_X1 c₁ c₂`. -/
theorem p1cd11_cr1 (c₁ c₂ : ℂ) :
    p1cco_cr (nodeU_chart (p1cdW c₁ c₂ 0)) (nodeU_chart (p1cdW c₁ c₂ 1))
      (nodeU_chart (p1cdW c₁ c₂ 2)) (nodeU_chart (p1cdW c₁ c₂ 3)) = p1cco_X1 c₁ c₂ := by
  simp only [p1cdW, nodeSa_chi_chi_symm]; rfl

/-- **Type `11`**: `(σ₁, σ₂, z_k; z_j)` read in `χ` is `p1cco_X2 c₁ c₂`. -/
theorem p1cd11_cr2 (c₁ c₂ : ℂ) :
    p1cco_cr (nodeU_chart (p1cdW c₁ c₂ 0)) (nodeU_chart (p1cdW c₁ c₂ 1))
      (nodeU_chart (p1cdW c₁ c₂ 2)) (nodeU_chart (p1cdW c₁ c₂ 4)) = p1cco_X2 c₁ c₂ := by
  simp only [p1cdW, nodeSa_chi_chi_symm]; rfl

/-! ## 9. The points on the glued surfaces -/

lemma p1cd_not_disc_pt0 : ¬ nodeSa_disc (pt 0) := by
  rw [nodeSa_not_disc_iff]
  refine Or.inr ⟨pt_ne_neg 0, ?_⟩
  rw [p1cd_chi_pt0, norm_one]; exact p1tco_exp_neg_two_pi_lt_one

lemma p1cd_not_disc_pt1 : ¬ nodeSa_disc (pt 1) := by
  rw [nodeSa_not_disc_iff]
  refine Or.inr ⟨pt_ne_neg 1, ?_⟩
  rw [nodeU_chart_pt1, Complex.norm_I]; exact p1tco_exp_neg_two_pi_lt_one

lemma p1cd_sig_pt0_gt : Real.exp (-2 * Real.pi) < ‖sig (pt 0)‖ := by
  rw [nodeSa_sig_pt0, norm_one]; exact p1tco_exp_neg_two_pi_lt_one

/-- **The points of type `10` on `S_{a₁}`**: `Ψ_{a₁}` (`nodeTwo_Psi`, the reading in `σ_B`) sends
`e₀, e₁ ∈ A` to `χ⁻¹(1/c₁), χ⁻¹(i/c₁)`, `e₀ ∈ B` to `e₀`, and the nodal point `-e₂ ∈ B` of the
node `B ∼ C` to `e₂`. -/
theorem p1cd10_nodeTwo (a₁ : ℂ) :
    nodeTwo_Psi a₁ (Sum.inl (nodeSa_core1 (pt 0) p1cd_not_disc_pt0)) = p1cdP (nodeSa_c a₁) ∧
      nodeTwo_Psi a₁ (Sum.inl (nodeSa_core1 (pt 1) p1cd_not_disc_pt1)) =
        p1cdQ (nodeSa_c a₁) ∧
      nodeTwo_Psi a₁ (Sum.inl (nodeSa_core2 (pt 0) p1cd_not_disc_pt0)) = pt 0 ∧
      nodeTwo_Psi a₁ (Sum.inl (nodeSa_core2 (-pt 2) nodeSa_not_disc_neg)) = pt 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nodeTwo_Psi_core1 a₁ _ _ (pt_ne_neg 0), p1cd_chi_pt0, mul_one, p1cdP, one_div]
  · rw [nodeTwo_Psi_core1 a₁ _ _ (pt_ne_neg 1), nodeU_chart_pt1, p1cdQ, div_eq_inv_mul]
  · rw [nodeTwo_Psi_core2, nodeSa_sig_pt0, p1cd_pt0_eq]
  · rw [nodeTwo_Psi_core2, nodeSa_sig_neg_pt2, p1cd_pt2_eq]

/-- `r(e₀) = e₀` for the half-turn `r = ntFlip`. -/
lemma p1cd_flip_pt0 : rotS ntFlip (pt 0) = pt 0 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [ntFlip_apply, pt]

/-- `r(e₂) = -e₂` for the half-turn `r = ntFlip`. -/
lemma p1cd_flip_pt2 : rotS ntFlip (pt 2) = -pt 2 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [ntFlip_apply, pt, coe_neg_sphere]

/-- **The points of type `01` on `S_{a₂}`**: in the one-node model of `B ∼ C` (`nodeSa_Phi`, `B`
the first sphere turned by `r`, `C` the second sphere), read through `R : χ ↦ 1/χ`
(`gwIso_R`): `z_k = e₀ ∈ B` goes to `e₀`, the nodal point `e₂ ∈ B` of `A ∼ B` to `e₂`, and
`e₀, e₁ ∈ C` to `χ⁻¹(1/c₂), χ⁻¹(i/c₂)`. -/
theorem p1cd01_ghost (a₂ : ℂ) (hk : ¬ nodeSa_disc (rotS ntFlip (pt 0)))
    (hn : ¬ nodeSa_disc (rotS ntFlip (pt 2))) :
    gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core1 (rotS ntFlip (pt 0)) hk))) = pt 0 ∧
      gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core1 (rotS ntFlip (pt 2)) hn))) = pt 2 ∧
      gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core2 (pt 0) p1cd_not_disc_pt0))) =
        p1cdP (nodeSa_c a₂) ∧
      gwIso_R (nodeSa_Phi a₂ (Sum.inl (nodeSa_core2 (pt 1) p1cd_not_disc_pt1))) =
        p1cdQ (nodeSa_c a₂) := by
  have hc := nodeSa_c_ne_zero a₂
  have hR : ∀ {z : ℂ}, z ≠ 0 → gwIso_R (nodeU_chart.symm z) = nodeU_chart.symm z⁻¹ := by
    intro z hz
    rw [gwIso_R_apply, nodeSaMfd_inv_eq (p1cd_chi_symm_ne_pt2 hz), one_mul,
      p1cd_sig_chi_symm hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nodeSa_Phi_core1, p1cd_flip_pt0, gwIso_R_pt0]
  · rw [nodeSa_Phi_core1, p1cd_flip_pt2, gwIso_R_neg_pt2]
  · rw [nodeSa_Phi_core2, nodeSa_sig_pt0, mul_one, hR hc, p1cdP, one_div]
  · rw [nodeSa_Phi_core2, nodeSa_sig_pt1, hR (mul_ne_zero hc (neg_ne_zero.2 Complex.I_ne_zero)),
      p1cdQ]
    congr 1
    field_simp
    rw [Complex.I_sq]

/-- **The points of type `11` on `S_{(a₁, a₂)}`**: `Φ_{(a₁, a₂)}` (`nodeTwo_Phi`) sends
`e₀, e₁ ∈ A`, `e₀ ∈ B`, `e₀, e₁ ∈ C` to the five marked points of `p1CDom11`. -/
theorem p1cd11_nodeTwo (a₁ a₂ : ℂ) :
    nodeTwo_Phi a₁ a₂ (nodeTwo_ptA a₁ a₂ (pt 0) p1cd_not_disc_pt0) =
        p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 0 ∧
      nodeTwo_Phi a₁ a₂ (nodeTwo_ptA a₁ a₂ (pt 1) p1cd_not_disc_pt1) =
        p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 1 ∧
      nodeTwo_Phi a₁ a₂ (nodeTwo_ptB a₁ a₂ (pt 0) p1cd_not_disc_pt0 p1cd_sig_pt0_gt) =
        p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 2 ∧
      nodeTwo_Phi a₁ a₂ (nodeTwo_ptC a₁ a₂ (pt 0) p1cd_not_disc_pt0) =
        p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 3 ∧
      nodeTwo_Phi a₁ a₂ (nodeTwo_ptC a₁ a₂ (pt 1) p1cd_not_disc_pt1) =
        p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 4 := by
  obtain ⟨hA, -, -, hB, -, hC⟩ := nodeTwo_Phi_pieces a₁ a₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hA _ _ (pt_ne_neg 0), p1cd_chi_pt0, mul_one]
    change _ = nodeU_chart.symm (1 / nodeSa_c a₁); rw [one_div]
  · rw [hA _ _ (pt_ne_neg 1), nodeU_chart_pt1]
    change _ = nodeU_chart.symm (Complex.I / nodeSa_c a₁); rw [div_eq_inv_mul]
  · rw [hB, nodeSa_sig_pt0]; rfl
  · rw [hC, nodeSa_sig_pt0, mul_one]; rfl
  · rw [hC, nodeSa_sig_pt1]
    change _ = nodeU_chart.symm (-Complex.I * nodeSa_c a₂); rw [mul_comm]

end GWMemoir
