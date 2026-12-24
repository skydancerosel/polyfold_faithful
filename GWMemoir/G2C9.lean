import GWMemoir.G2C8

/-!
# `∂̄_J` for a family of slices, and a witness with two uniformizers and group `ℤ/2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.10, 1.11 and 4.6
(pp. 8, 101), Proposition 3.39.

* **`g2c_family`**: for a family with `G2cData`, a section with `G2cSec` and the chart statements
  `G2cChartStmt` on every uniformizer: `G2cCRProps`, and the index `d` for every orientation on the
  model functor.
* **`g2cSl_family`**: the same for a finite family of slices of one uniformizer with an equivariant
  section, from the statements over that uniformizer.
* **`g2cW_data`**, **`g2c_witness`**: three slices of the uniformizer at the self-node with the
  bundle of the forms: the groups are `ℤ/2`, `ℤ/2`, `1`, the first two uniformizers overlap and
  neither contains the other, an object has isotropy `ℤ/2`, the fibre is not zero and the generator
  of the isotropy group moves a vector of it; `G2cData` holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The section for a family, from the chart statements -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

/-- **The Cauchy–Riemann section of a family of uniformizers with finite groups** (memoir Theorems
1.11 and 4.6): from `G2cData`, the values `g_i` with `G2cSec`, and on every chart Propositions 4.7,
4.23, 4.25 with filling index `d`: `∂̄_J` has `G2cCRProps` (so it is an sc-Fredholm section with
tame germs, `g2cCR_theorem_1_11`), and its index is `d`. -/
theorem g2c_family {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
    [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [T2Space Λ] {I : G1ycInv Φ Λ} {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)}
    {T : G2cCocycle D} (hH : G2cData I T) {Lb : StableMapLabel om m k δ C}
    {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g) (k' : ℕ) (δ' : ℝ) {d : ℕ}
    (h : ∀ i, G2cChartStmt (D i).B (fun q => (D i).lift q (g i q)) d) :
    ∃ hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
        (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH),
      ∀ o : OrientationRep (g2cSecOf hH hs k' δ' hcr),
        o.a = g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) _ _ _ _ _ hcr →
        G2cIndex o d :=
  have hcr := g2cCR_family hH hs k' δ' (fun i => (h i).prop47) fun i => (h i).chart
  ⟨hcr, fun o ho => g2c_index_4_6 hH hs k' δ' hcr (fun i => (h i).index) o ho⟩

/-- **The Cauchy–Riemann section for a finite family of slices** of one uniformizer `Ψ` with bundle
data `D`, from an equivariant section `g` over `Ψ` and its chart statements. -/
theorem g2cSl_family {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {F : Type 1}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (D : GwIsoBunData Ψ F) {κ : Type}
    [Finite κ] (s : κ → G1ycSl Ψ) (hΨ : ∀ α, ∃ q, C.toGroupoidStr.Isomorphic α (Ψ.obj q))
    (hs : ∀ q : Ψ.O, ∃ i, ∃ g : Ψ.G, g • q ∈ (s i).V) (hsc : SecondCountableTopology Ψ.O)
    (htf : ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y) {Lb : StableMapLabel om m k δ C}
    {g : ∀ q, D.rep.L q} (hg : G2cEqSec D g J Lb) (k' : ℕ) (δ' : ℝ) {d : ℕ}
    (h : G2cChartStmt D.B (fun q => D.lift q (g q)) d) :
    have : ∀ i, Nonempty ((s i).unif).O := fun i => (s i).nonempty
    have hH := g2cSl_data D s hΨ hs hsc htf
    ∃ hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH (g2cSl_sec D s g hg) k' δ')
        (g2cRepOf_dbarInDom hH (g2cSl_sec D s g hg) k' δ') (g2cBdlC hH),
      ∀ o : OrientationRep (g2cSecOf hH (g2cSl_sec D s g hg) k' δ' hcr),
        o.a = g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) _ _ _ _ _ hcr →
        G2cIndex o d :=
  have : ∀ i, Nonempty ((s i).unif).O := fun i => (s i).nonempty
  g2c_family (g2cSl_data D s hΨ hs hsc htf) (g2cSl_sec D s g hg) k' δ' (g2cSl_stmt D s g h)

end Fam

/-! ## 2. The witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The bundle of the forms over the uniformizer at the self-node. -/
abbrev g2cW_D : GwIsoBunData (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ)
    (gwIsoFB_F (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)) :=
  gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ

/-- **`G2cData` for the three slices** of the uniformizer at the self-node with the bundle of the
forms. -/
theorem g2cW_data [Nontrivial E] (q : (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).O) :
    G2cData (g1ycSlInv (g1ycW_sl3 om S j hD hS hF hδ0 hδ hβ q))
      (g2cSlT (g2cW_D om J S j hD hS hF hδ0 hδ hβ) (g1ycW_sl3 om S j hD hS hF hδ0 hδ hβ q)) :=
  g2cSl_data _ _ (g1ycW_all om S j hD hS hF hδ0 hδ hβ)
    (fun x => let ⟨b, h⟩ := g1ycW_cover om S j hD hS hF hδ0 hδ hβ x
      ⟨some b, 1, (one_smul (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).G x).symm ▸ h⟩)
    (gwIsoLRed_core_secondCountable om S j hD hS hF hδ0 hδ hβ)
    (gwIsoLF_isTangentFaithfulAt om S j hD hS hF hδ0 hδ hβ)

include om J hβ in
/-- **The conditions of `G2cData` hold for a family with isotropy**: at the self-node, for every
`E ≠ 0` and every `J`, there are three uniformizers with groups of order `2`, `2`, `1`, bundle data
and a cocycle with `G2cData`; the first two overlap and neither contains the other, an object of the
first has an automorphism group of order `2`, and an element of its group moves a vector of the
fibre there. -/
theorem g2c_witness [Nontrivial E] :
    ∃ (C : GroupoidalCategory.{1}) (Φ : Option Bool → C.Uniformizer) (F : Type 1)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
      (D : ∀ i, GwIsoBunData (Φ i) F) (T : G2cCocycle D) (G : Type 1) (_ : Group G)
      (I : G1ycInv Φ (G1ycDisc G)), G2cData I T ∧
      (∀ b, Nat.card (Φ (some b)).G = 2) ∧
      (∃ q q', C.toGroupoidStr.Isomorphic ((Φ (some false)).obj q) ((Φ (some true)).obj q')) ∧
      (∃ q, ∀ q', ¬ C.toGroupoidStr.Isomorphic ((Φ (some false)).obj q)
        ((Φ (some true)).obj q')) ∧
      (∃ q', ∀ q, ¬ C.toGroupoidStr.Isomorphic ((Φ (some false)).obj q)
        ((Φ (some true)).obj q')) ∧
      ∃ q, Nat.card (C.toGroupoidStr.Isotropy ((Φ (some false)).obj q)) = 2 ∧
        ∃ (h : (Φ (some false)).G) (v : F), h • q = q ∧ v ∈ (D (some false)).rep.L q ∧
          (D (some false)).rep.act h v ≠ v := by
  obtain ⟨A, S, j, hD, hS, hF, -, -, ⟨-, q, -⟩, -, -⟩ := gwIsoLF_witness om hβ
  have hδ0 := nodeWeights_spec.1
  have hδ := nodeWeights_spec.2.2 0
  obtain ⟨h1, h2, h3⟩ := g1ycW_two om S j hD hS hF hδ0 hδ hβ
  refine ⟨_, fun i => (g1ycW_sl3 om S j hD hS hF hδ0 hδ hβ q i).unif, _, _, _, inferInstance, _,
    g2cSlT (g2cW_D om J S j hD hS hF hδ0 hδ hβ) (g1ycW_sl3 om S j hD hS hF hδ0 hδ hβ q), _,
    inferInstance, _, g2cW_data om J S j hD hS hF hδ0 hδ hβ q,
    g1ycW_card_sl om S j hD hS hF hδ0 hδ hβ, h1, h2, h3, ?_⟩
  have h1 := gwIsoKP_a1_pos hF
  have hf : gwIsoLF_zero S j hD hF hδ0 hβ ∈ (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).V := by
    change ‖(0 : ℂ)‖ < 2 * (gwIsoKP_a1 A hF / 3)
    rw [norm_zero]
    linarith
  let z : (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.O := ⟨_, hf⟩
  have hz : ∀ g : (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.G, g • z = z := fun g =>
    Subtype.ext (ULift.ext _ _ (Subtype.ext (Prod.ext rfl (map_zero _))))
  have e : MulAction.stabilizer (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.G z = ⊤ :=
    eq_top_iff.2 fun g _ => hz g
  obtain ⟨v, -, hv⟩ := gwIsoFT_exists_ne om J S j hD hS hF hδ0 hδ hβ
  refine ⟨z, ?_, ⟨_, Subgroup.mem_top (ULift.up (Multiplicative.ofAdd 1))⟩, v, hz _, ?_, hv⟩
  · refine (Nat.card_congr (g1ycStabEquiv
      (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif z).toEquiv).symm.trans ?_
    rw [e, Subgroup.card_top]
    exact g1ycW_card_sl om S j hD hS hF hδ0 hδ hβ false
  · have hL := gwIsoFT_rep_L_zero om J S j hD hS hF hδ0 hδ hβ
      (q := gwIsoLF_zero S j hD hF hδ0 hβ) rfl
    exact (SetLike.ext_iff.1 hL v).2 trivial

end Witness

end GWMemoir
