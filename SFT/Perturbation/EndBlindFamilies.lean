import SFT.Perturbation.EndBlindSectionsTriv
import SFT.Perturbation.EndBlindCutoff
import SFT.Perturbation.ParamOntoDense
import SFT.Perturbation.ExtensionBuildings
import Polyfold.Chapter15.RestrictedClassCollarWitness

/-!
# Families of end-blind multisections off the boundary

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory*, Theorem 15.3.7 (pp. 694–696) and Definition 13.2.10.

For the extension of a perturbation from the boundary (`exists_extension_generalPosition`) the class of multisections needs, at every point `x` off the boundary which solves the perturbed equation, a linear family `Λ_t` of the class
which is supported off the boundary and such that the linearizations at `x` with the parameters `t` are onto.

* `cutSec`: a section, cut off by two functions in an open set.
* `BlindNear.smul`: the product with a function of the class.
* **`hasFamilies_ebClass`**: the class `ebClass a` of the end-blind multisections has such families, for a representative with tame Fredholm germ data.  The parameter vectors are values at `x` of the sections of `EndBlindSectionsTriv`,
  which are dense in the fibre; the cut-off functions are those of the class (`exists_cutoff_ebClass`); the family is the atomic family of the seeds (`SeedData.Λ`).
* **`hasFamilies_ebClass_dbarJ`**: this for all representatives of the Cauchy–Riemann section on the space of stable buildings.
* **`exists_extension_endBlind_dbarJ`**: the extension theorem from the boundary with end-blind multisections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open Polyfold.GCT.VectorBundle Polyfold.StrongBundle

/-! ## 1. Sections with cut-offs -/

namespace Polyfold.SBLocalization

universe u

variable {A : SEP.{u}}

open Classical in
/-- **The section `f g s` on `V`, zero elsewhere.** -/
noncomputable def cutSec (V : Set A.Obj) (f g : A.Obj → ℝ) (s : A.Obj → A.W) (y : A.Obj) : A.W := if y ∈ V then sectionSmul A.P f (sectionSmul A.P g s) y else fiberZero A.P y

theorem cutSec_eqOn (V : Set A.Obj) (f g : A.Obj → ℝ) (s : A.Obj → A.W) : EqOn (cutSec V f g s) (sectionSmul A.P f (sectionSmul A.P g s)) V := fun _ hy => if_pos hy

theorem isSection_cutSec (V : Set A.Obj) (f g : A.Obj → ℝ) {s : A.Obj → A.W} (hs : IsSection A.P s) : IsSection A.P (cutSec V f g s) := fun y => by
  unfold cutSec
  split_ifs
  · exact hs.sectionSmul.sectionSmul y
  · exact proj_fiberZero _ y

theorem sectionSmul_of_one {f : A.Obj → ℝ} {s : A.Obj → A.W} (hs : IsSection A.P s) {y : A.Obj} (h : f y = 1) : sectionSmul A.P f s y = s y := by
  rw [sectionSmul_apply hs, h, one_smul]

theorem sectionSmul_of_zero {f : A.Obj → ℝ} {s : A.Obj → A.W} (hs : IsSection A.P s) {y : A.Obj} (h : f y = 0) : sectionSmul A.P f s y = fiberZero A.P y := by
  rw [sectionSmul_apply hs, h, zero_smul]; rfl

theorem cutSec_of_zero {V : Set A.Obj} {f g : A.Obj → ℝ} {s : A.Obj → A.W} (hs : IsSection A.P s) {y : A.Obj} (h : f y = 0 ∨ g y = 0) : cutSec V f g s y = fiberZero A.P y := by
  unfold cutSec
  split_ifs
  · rcases h with h | h
    · exact sectionSmul_of_zero hs.sectionSmul h
    · rw [sectionSmul_apply hs.sectionSmul]
      have h1 : (⟨sectionSmul A.P g s y, hs.sectionSmul y⟩ : A.P ⁻¹' {y}) = 0 := Subtype.ext (sectionSmul_of_zero hs h)
      rw [h1, smul_zero]; rfl
  · rfl

theorem paramSec_congr_pt {ℓ : ℕ} {s s' : Fin ℓ → A.Obj → A.W} (hs : ∀ j, IsSection A.P (s j)) (hs' : ∀ j, IsSection A.P (s' j)) (t : Fin ℓ → ℝ) {y : A.Obj} (h : ∀ j, s j y = s' j y) : paramSec s t y = paramSec s' t y := by
  rw [paramSec_apply hs, paramSec_apply hs']
  exact congrArg Subtype.val (Finset.sum_congr rfl fun j _ => congrArg (t j • ·) (Subtype.ext (h j)))

/-- **An sc⁺-section over the whole space** from the local condition. -/
theorem IsScPlusSectionOn.isScPlusSection {s : A.Obj → A.W} (h : IsScPlusSectionOn A s univ) : A.B.IsScPlusSection s :=
  let ⟨h1, G, h2, h3⟩ := h
  (StrongBundle.isScPlusSection_iff _ _).2 ⟨fun y => h1 y (mem_univ y), G, funext fun y => h2 y (mem_univ y), h3⟩

/-- **The cut-off section is sc⁺ and has its support in `V`**: `s` is sc⁺ on `U ⊇ V`, `f` is sc-smooth with support in `V'`, `g` is sc-smooth on `V'`, and `g = 0` on `O ∩ V'` for an open `O` which contains `cl(V) ∖ V`. -/
theorem isScPlusSection_cutSec {V V' U O : Set A.Obj} {f g : A.Obj → ℝ} {s : A.Obj → A.W} (hV : IsOpen V) (hV' : IsOpen V') (hO : IsOpen O) (hVU : V ⊆ U) (hs : IsSection A.P s)
    (hsU : IsScPlusSectionOn A s U) (hf : A.X.PObj.IsScSmoothMap realPolyfold f) (hfV : tsupport f ⊆ V') (hg : A.X.PObj.IsScSmoothOn realPolyfold g V') (hgO : ∀ x ∈ O ∩ V', g x = 0) (hVO : closure V \ V ⊆ O) :
    A.B.IsScPlusSection (cutSec V f g s) ∧ sectionSupport A.P (cutSec V f g s) ⊆ V := by
  have h0 : ∀ y ∉ V, ∃ N : Set A.Obj, IsOpen N ∧ y ∈ N ∧ EqOn (fiberZero A.P) (cutSec V f g s) N := fun y hy => by
    by_cases hc : y ∈ closure V
    · refine ⟨O, hO, hVO ⟨hc, hy⟩, fun z hz => (cutSec_of_zero hs ?_).symm⟩
      by_cases hz' : z ∈ V'
      · exact Or.inr (hgO z ⟨hz, hz'⟩)
      · exact Or.inl (image_eq_zero_of_notMem_tsupport fun h => hz' (hfV h))
    · exact ⟨(closure V)ᶜ, isClosed_closure.isOpen_compl, hc, fun z hz => (if_neg fun h => hz (subset_closure h)).symm⟩
  constructor
  · refine (IsScPlusSectionOn.of_locally isOpen_univ fun y _ => ?_).isScPlusSection
    by_cases hy : y ∈ V
    · by_cases hy' : y ∈ V'
      · have hN : IsOpen (V ∩ V') := hV.inter hV'
        refine ⟨_, hN, ⟨hy, hy'⟩, subset_univ _, ?_⟩
        have h1 := (hsU.mono hN (inter_subset_left.trans hVU)).sectionSmul_on hN hs (hg.mono hN inter_subset_right)
        have h2 := h1.sectionSmul_on hN hs.sectionSmul (MPolyfold.IsScSmoothOn.mono hf hN (subset_univ _))
        exact h2.congr fun z hz => (cutSec_eqOn V f g s hz.1).symm
      · refine ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl, fun h => hy' (hfV h), subset_univ _, ?_⟩
        exact (isScPlusSectionOn_fiberZero (isClosed_tsupport f).isOpen_compl).congr fun z hz => (cutSec_of_zero hs (Or.inl (image_eq_zero_of_notMem_tsupport hz))).symm
    · obtain ⟨N, h1, h2, h3⟩ := h0 y hy
      exact ⟨N, h1, h2, subset_univ _, (isScPlusSectionOn_fiberZero h1).congr h3⟩
  · intro y hy
    by_contra hn
    obtain ⟨N, h1, h2, h3⟩ := h0 y hn
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy N h1 h2
    exact hz' (h3 hz).symm

end Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-! ## 2. Rules for end-blind sections near a point -/

theorem BlindNear.fiberZero (x : a.S.A.Obj) : BlindNear a x (Polyfold.fiberZero a.S.A.P) := fun T _ _ => ⟨0, T.V, T.iso.base.isOpen_source, T.mem, Subset.rfl, ChartTriv.isBlind_fiberZero⟩

/-- **The product with a function of the class.** -/
theorem BlindNear.smul {x : a.S.A.Obj} {s : a.S.A.Obj → a.S.A.W} (h : BlindNear a x s) (hs : IsSection a.S.A.P s) {β : a.S.A.Obj → ℝ} (hβ : (ebClass a).fn β x) : BlindNear a x (sectionSmul a.S.A.P β s) := fun T d hd => by
  obtain ⟨L, N, h1, h2, h3, h4⟩ := h T d hd
  obtain ⟨L', V, h5, h6, h7⟩ := (ebClass_fn_iff T hd).1 hβ
  exact ⟨max L L', N ∩ V, h1.inter h5, ⟨h2, h6⟩, inter_subset_left.trans h3, (h4.mono (le_max_left _ _) inter_subset_left).smul (h7.mono (le_max_right _ _) (h1.inter h5) inter_subset_right) hs⟩

/-- **The atomic family of the seeds is of the class** over a saturated set `Q₁`, if the seeds are end-blind near all points of `U(x) ∩ Q₁`. -/
theorem ebClass_mem_seed (S : SeedData a.S.A) (t : Fin S.ℓ → ℝ) {Q₁ : Set a.S.A.Obj} (hQ₁ : a.S.A.X.IsSaturated Q₁) (h : ∀ y ∈ S.R.U ∩ Q₁, BlindNear a y (paramSec S.s t)) {z : a.S.A.Obj} (hz : z ∈ Q₁) : (ebClass a).mem (S.Λ t) z := by
  have hΛ := (S.isScPlusMultisection_Λ t).1
  have h1 : ∀ y ∈ S.R.U ∩ Q₁, (ebClass a).mem (S.Λ t) y := fun y hy => by
    refine ebClass_mem_of_rep S.R.isOpen_U hy.1 (S.isLocalRepOn_branch t) fun i => ?_
    set k := (@Fintype.equivFin (a.S.A.X.Isotropy S.x) (Fintype.ofFinite _)).symm i with hk
    have hsrc : a.S.A.X.src (S.R.Γ k (S.R.Φ k⁻¹ y)) = S.R.Φ k⁻¹ y := S.R.src_Γ k _ (S.R.mapsTo_Φ k⁻¹ hy.1)
    have htgt : a.S.A.X.tgt (S.R.Γ k (S.R.Φ k⁻¹ y)) = y := by rw [S.R.tgt_Γ k _ (S.R.mapsTo_Φ k⁻¹ hy.1), S.R.Φ_Φ_inv k hy.1]
    set φ := S.R.Γ k (S.R.Φ k⁻¹ y) with hφ
    have hs : IsSection a.S.A.P (paramSec S.s t) := isSection_paramSec _ _
    have hsQ : a.S.A.X.src φ ∈ S.R.U ∩ Q₁ := by
      refine ⟨by rw [hsrc]; exact S.R.mapsTo_Φ k⁻¹ hy.1, ?_⟩
      have h2 := a.S.A.X.isSaturated_iff.1 hQ₁ (a.S.A.X.inv φ)
      rw [a.S.A.X.src_inv, a.S.A.X.tgt_inv, htgt] at h2
      exact h2 hy.2
    have h3 := (h _ hsQ).transSec hs
    rw [htgt] at h3
    obtain ⟨N, hN, hyN, he⟩ := natTerm_eqOn_transSec S.R hs k hy.1
    refine h3.congr (hN.inter S.R.isOpen_U) ⟨hyN, hy.1⟩ fun y' hy' => ?_
    exact (natTerm_paramSec S.R (fun j => (S.isScPlusSection j).1) t k hy'.2).symm.trans (he hy'.1)
  by_cases hr : z ∈ a.S.A.X.saturation S.R.U
  · obtain ⟨y, hy, hyz⟩ := hr
    obtain ⟨φ, rfl, rfl⟩ := a.S.A.X.π_eq_π_iff.1 hyz
    refine ebClass_mem_of_mor hΛ φ (h1 _ ⟨hy, ?_⟩)
    have h2 := a.S.A.X.isSaturated_iff.1 hQ₁ (a.S.A.X.inv φ)
    rw [a.S.A.X.src_inv, a.S.A.X.tgt_inv] at h2
    exact h2 hz
  · have hO : IsOpen (a.S.A.X.saturation (closure S.V))ᶜ := (S.atom t).isClosed_saturation_closure_V.isOpen_compl
    refine ebClass_mem_of_rep hO (fun h2 => hr ((S.atom t).saturation_closure_V_subset h2)) (S.isLocalRepOn_zero t) fun _ => ?_
    rw [paramSec_fiberZero]
    exact BlindNear.fiberZero z

/-! ## 3. The families -/

variable (a) in
/-- **The class of the end-blind multisections has parameter families off the boundary**, for a representative whose section functor has tame Fredholm germ data over a tame ep-groupoid with bump functions. -/
theorem hasFamilies_ebClass (hX : a.S.A.X.IsTame) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) :
    (ebClass a).HasFamilies a.F a.S.A.X.PObj.boundary := by
  intro V Λ C hV hVs hΛ _ hC hCV x hxC hxZ hpos
  have hsec : IsSection a.S.A.P a.F := hft.isScSmooth.1
  have hZ : IsClosed a.S.A.X.PObj.boundary := a.S.A.X.PObj.isClosed_boundary
  have hZs : a.S.A.X.IsSaturated a.S.A.X.PObj.boundary := isSaturated_boundary
  obtain ⟨ψ, hψ, hψφ, -, hψV, P, hPo, hPs, hCP, hPV, hψ1⟩ := exists_cutoff_functor hbump hV hVs hC hCV
  set Λ₀ := multisectionSmulFun ψ Λ with hΛ₀def
  have hΛ₀ : IsScPlusMultisection a.S.A Λ₀ := isScPlusMultisection_cutoff hVs hΛ.1 (fun y hy => (ebClass a).hasRepNear (hΛ.2 y hy)) hψ hψφ hψV
  have hΛ₀P : ∀ w, a.S.A.P w ∈ P → Λ₀ w = Λ w := fun w hw => by
    rw [hΛ₀def]
    unfold multisectionSmulFun
    rw [hψ1 _ hw, multisectionSmul_one]
  set y₀ := a.S.A.X.PObj.levelVal 1 x with hy₀
  have hpos₀ : 0 < Λ₀ (a.F y₀) := by rw [hΛ₀P _ (by rw [hsec]; exact hCP hxC)]; exact hpos
  -- the vectors
  obtain ⟨ℓ₀, S₀, hS₀, W₀, -, hxW₀, hW₀⟩ := exists_preSeedRel hX (MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough hbump) hf hft hΛ₀ hpos₀
  obtain ⟨T, hT, hT0⟩ := exists_triv_centered a y₀
  obtain ⟨ℓ, d, hd, hd'⟩ := exists_isParamOntoVecRel_of_dense hf hΛ₀ (hW₀ x hxW₀ hpos₀) T.mem_closure_offSub
  choose η hη hηd using fun j => (T.mem_offSub_iff (d j)).1 (hd j)
  obtain ⟨N, hNo, hxN, hNT, hN⟩ := T.exists_blindNear_offSec hT (hT0 hxZ) hη
  -- the neighbourhoods and the cut-off functions
  have hW₁ : IsOpen (V ∩ (a.S.A.X.PObj.boundary)ᶜ ∩ N) := (hV.inter hZ.isOpen_compl).inter hNo
  obtain ⟨R, V', hprop, hRU, hVo, hxV, hVinv, hVcl⟩ := exists_atomicNbhd y₀ hW₁ ⟨⟨hCV hxC, hxZ⟩, hxN⟩
  have hVN : V' ⊆ N := (subset_closure.trans hVcl).trans (hRU.trans inter_subset_right)
  have hsatO : IsOpen (a.S.A.X.saturation V') := (a.S.A.X.proposition_7_1_8 V' hVo).preimage a.S.A.X.continuous_π
  have hsatS : a.S.A.X.IsSaturated (a.S.A.X.saturation V') := EpGroupoid.isSaturated_preimage_π _ _
  obtain ⟨Vχ, χ, hVχ, hVχs, hCχ, -, hχ, -, ⟨O, hO, hDO, hχO⟩, O', -, hDO', hχO'⟩ := exists_cutoff_ebClass a hC (D₀ := (a.S.A.X.saturation V')ᶜ) (D₁ := a.S.A.X.π ⁻¹' {a.S.A.X.π y₀})
    (EpGroupoid.isSaturated_compl _ hsatS) hsatO.isClosed_compl (EpGroupoid.isSaturated_preimage_π _ _) (isClosed_singleton.preimage a.S.A.X.continuous_π)
    (disjoint_left.2 fun z hz hz' => hz ⟨y₀, hxV, (show a.S.A.X.π z = a.S.A.X.π y₀ from hz').symm⟩)
  have hχs : a.S.A.X.PObj.IsScSmoothOn realPolyfold χ Vχ := MPolyfold.IsScSmoothOn.of_locally hVχ fun z hz => by
    obtain ⟨T', -⟩ := exists_triv_centered a z
    obtain ⟨L, V₁, h1, h2, h3⟩ := (ebClass_fn_iff T' T'.i.X.isDiscs_chart).1 (hχ z hz).1
    exact ⟨_, h1.inter hVχ, ⟨h2, hz⟩, inter_subset_right, h3.smooth.mono (h1.inter hVχ) inter_subset_left⟩
  obtain ⟨ψ₁, hψ₁, -, -, hψ₁V, Q₁, hQ₁o, hQ₁s, hCQ₁, hQ₁V, hψ₁1⟩ := exists_cutoff_functor hbump hVχ hVχs hC hCχ
  have hVO : closure V' \ V' ⊆ O := fun z hz => hDO fun hzs => by
    have h1 : z ∈ (a.S.A.X.saturation V' \ V') ∩ R.U := ⟨⟨hzs, hz.2⟩, hVcl hz.1⟩
    rw [EpGroupoid.saturation_diff_inter_eq_empty R (subset_closure.trans hVcl) hVinv] at h1
    exact h1
  -- the seeds
  have hσ := fun j => T.isSection_offSec (η j)
  have hseed := fun j => isScPlusSection_cutSec (f := ψ₁) hVo hVχ hO (hVN.trans hNT) (hσ j) (T.isScPlusSectionOn_offSec (offF_smooth (hη j))) hψ₁ hψ₁V hχs hχO hVO
  let S : SeedData a.S.A := ⟨y₀, R, hprop, V', hVo, hxV, hVinv, hVcl, ℓ, fun j => cutSec V' ψ₁ χ (T.offSec (η j)), fun j => (hseed j).1, fun j => (hseed j).2⟩
  have hUsat : a.S.A.X.saturation S.R.U ⊆ V ∩ (a.S.A.X.PObj.boundary)ᶜ :=
    EpGroupoid.saturation_subset_of_isSaturated (X := a.S.A.X) (EpGroupoid.isSaturated_inter hVs (EpGroupoid.isSaturated_compl _ hZs)) (hRU.trans inter_subset_left)
  have hblind : ∀ (t : Fin S.ℓ → ℝ), ∀ y ∈ S.R.U ∩ Q₁, BlindNear a y (paramSec S.s t) := fun t y hy => by
    by_cases hyV : y ∈ V'
    · have h1 : BlindNear a y (sectionSmul a.S.A.P χ (T.offSec (∑ j, t j • η j))) := (hN t y (hVN hyV)).smul (T.isSection_offSec _) (hχ y (hQ₁V hy.2)).1
      refine h1.congr (hVo.inter hQ₁o) ⟨hyV, hy.2⟩ fun z hz => ?_
      have h2 : ∀ j, S.s j z = sectionSmul a.S.A.P χ (T.offSec (η j)) z := fun j =>
        (cutSec_eqOn V' ψ₁ χ (T.offSec (η j)) hz.1).trans (sectionSmul_of_one (hσ j).sectionSmul (hψ₁1 z hz.2))
      refine (paramSec_congr_pt (fun j => (S.isScPlusSection j).1) (fun j => (hσ j).sectionSmul) t h2).trans ((congrFun (paramSec_sectionSmul hσ χ t) z).trans ?_)
      have h3 := T.paramSec_offSec η t (hNT (hVN hz.1))
      rw [sectionSmul_apply (isSection_paramSec _ _), sectionSmul_apply (T.isSection_offSec _)]
      exact congrArg (fun v : a.S.A.P ⁻¹' {z} => ((χ z • v : a.S.A.P ⁻¹' {z}) : a.S.A.W)) (Subtype.ext h3)
    · obtain ⟨N₁, h1, h2, h3⟩ : ∃ N₁ : Set a.S.A.Obj, IsOpen N₁ ∧ y ∈ N₁ ∧ ∀ z ∈ N₁, ∀ j, S.s j z = Polyfold.fiberZero a.S.A.P z := by
        have hy' : y ∈ (⋃ j, sectionSupport a.S.A.P (S.s j))ᶜ := fun h => hyV (let ⟨j, hj⟩ := mem_iUnion.1 h; S.support_subset j hj)
        refine ⟨_, (isClosed_iUnion_of_finite fun j => isClosed_closure).isOpen_compl, hy', fun z hz j => ?_⟩
        by_contra hne
        exact hz (mem_iUnion.2 ⟨j, subset_closure hne⟩)
      refine (BlindNear.fiberZero y).congr h1 h2 fun z hz => ?_
      rw [paramSec_congr_pt (fun j => (S.isScPlusSection j).1) (fun _ => isSection_fiberZero) t (h3 z hz), paramSec_fiberZero]
  -- the values at `x`
  have hval : ∀ j, S.s j y₀ = (d j).1 := fun j => by
    have h1 : χ y₀ = 1 := hχO' y₀ ⟨hDO' rfl, hCχ hxC⟩
    refine (cutSec_eqOn V' ψ₁ χ (T.offSec (η j)) hxV).trans ((sectionSmul_of_one (hσ j).sectionSmul (hψ₁1 y₀ (hCQ₁ hxC))).trans ((sectionSmul_of_one (hσ j) h1).trans (hηd j)))
  have hW : ∀ y : a.S.A.X.PObj.Level 1, a.S.A.X.PObj.levelVal 1 y ∈ ({y₀} : Set a.S.A.Obj) → 0 < Λ₀ (a.F (a.S.A.X.PObj.levelVal 1 y)) →
      IsParamOntoVecRel a.F Λ₀ y (fun j => ⟨S.s j (a.S.A.X.PObj.levelVal 1 y), (S.isScPlusSection j).1 _⟩) := fun y hy _ => by
    obtain rfl : y = x := a.S.A.X.PObj.levelVal_injective 1 hy
    have h1 : (fun j => (⟨S.s j (a.S.A.X.PObj.levelVal 1 y), (S.isScPlusSection j).1 _⟩ : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 y})) = d := funext fun j => Subtype.ext (hval j)
    rw [h1]; exact hd'
  have hxQ' : y₀ ∈ ⋂ k, S.R.U ∩ S.R.Φ k ⁻¹' {y₀} := mem_iInter.2 fun k => ⟨S.R.mem_U, S.R.Φ_self k⟩
  refine ⟨V ∩ Q₁, S.ℓ, S.Λ, hV.inter hQ₁o, EpGroupoid.isSaturated_inter hVs hQ₁s, subset_inter hCV hCQ₁, inter_subset_left,
    fun t => ⟨(S.isScPlusMultisection_Λ t).1.isWFunctorOn _, fun z hz => ebClass_mem_seed S t hQ₁s (hblind t) hz.2⟩, fun y _ => S.isLinearFamily y, fun t => ?_,
    (S.isParamOntoAtRel hf hΛ₀ hW x hxQ' hpos₀).congr hf (hΛ₀.hasRepNear _) (EqNear.symm ⟨P, hPo, hCP hxC, hΛ₀P⟩) ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ => rfl⟩⟩
  exact disjoint_left.2 fun z hz hzZ => (hUsat (S.domSupp_Λ_subset t hz)).2 hzZ.2

open StrongPolyfoldBundle in
/-- **The families for the representatives of a section with tame Fredholm germ data.** -/
theorem hasFamilies_ebClass_of_isTameFredholm {s : ScSection (crBundle 𝒬 h𝒞 H₃)} (hs : s.IsTameFredholm) (ha : ⟦a⟧ = s) : (ebClass a).HasFamilies a.F a.S.A.X.PObj.boundary :=
  hasFamilies_ebClass a (((crBundle 𝒬 h𝒞 H₃).isTame_iff).1 (isTame_crBundle _ _ _) a.S a.hS)
    (((crBundle 𝒬 h𝒞 H₃).polyfold.definition_16_1_5_one).1 (admitsBumpFunctions_crBundle _ _ _) _ (congrArg StrongPolyfoldBundle.polyfold a.hS)) (hs a ha).1 (hs a ha).2

/-! ## 4. The space of stable buildings -/

open StrongPolyfoldBundle

/-- **The families for the Cauchy–Riemann section**: over a closed manifold of dimension `2 n - 1`, `n ≥ 2`, with a stable Hamiltonian structure, in every representative of `∂̄_J̃`. -/
theorem hasFamilies_ebClass_dbarJ (hn : 2 ≤ n) (δ : WeightSequence J) (a : SectionRep (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions))
    (ha : ⟦a⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : (ebClass a).HasFamilies a.F a.S.A.X.PObj.boundary :=
  hasFamilies_ebClass_of_isTameFredholm (isTameFredholm_dbarJ hn δ) ha

/-- **The extension theorem with end-blind multisections**: `exists_extension_generalPosition_dbarJ` for the class `ebClass a`, whose two hypotheses are `hasCutoffs_ebClass` and `hasFamilies_ebClass_dbarJ`. -/
theorem exists_extension_endBlind_dbarJ (hn : 2 ≤ n) (δ : WeightSequence J) {𝒰 : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace}
    (h𝒰 : IsOpen 𝒰) (hS : IsCompact ((dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ∩ 𝒰)) (a : SectionRep (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions))
    (ha : ⟦a⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V₀ : Set a.S.A.Obj} (hV₀ : IsOpen V₀)
    (hV₀s : a.S.A.X.IsSaturated V₀) {Λ : a.S.A.W → ℚ≥0} (hΛ : (ebClass a).IsOver V₀ Λ) (hSV : solutionSet a.S.A.P a.F ∩ a.over 𝒰 ∩ a.S.A.X.PObj.boundary ⊆ V₀)
    (hB : IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary)))
    (hgp : ∀ x : a.S.A.X.PObj.Level 1, a.S.A.X.PObj.levelVal 1 x ∈ V₀ ∩ a.S.A.X.PObj.boundary → 0 < Λ (a.F (a.S.A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt a.F Λ x)
    (hBM : scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ⊆ a.over 𝒰) :
    ∃ (U V : Set a.S.A.Obj) (Λ' : a.S.A.W → ℚ≥0), IsOpen U ∧ a.S.A.X.IsSaturated U ∧ U ⊆ a.over 𝒰 ∧ solutionSet a.S.A.P a.F ∩ a.over 𝒰 ⊆ U ∧ scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ⊆ U ∧
      IsOpen V ∧ a.S.A.X.IsSaturated V ∧ V ⊆ V₀ ∧ U ∩ a.S.A.X.PObj.boundary ⊆ V ∧ IsScPlusMultisection a.S.A Λ' ∧ (ebClass a).IsOver U Λ' ∧ (∀ w, a.S.A.P w ∈ U ∩ V → Λ' w = Λ w) ∧
      IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ' ∩ U)) ∧ scaledSol a.F (Icc 0 1) Λ' ∩ U ∩ a.S.A.X.PObj.boundary = scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ∧
      ∀ x ∈ U, 0 < Λ' (a.F x) → IsInGeneralPositionAt a.F Λ' x :=
  exists_extension_generalPosition_dbarJ hn δ h𝒰 hS a ha (ebClass a) (hasCutoffs_ebClass a) (hasFamilies_ebClass_dbarJ hn δ a ha) hV₀ hV₀s hΛ hSV hB hgp hBM

end SFT
