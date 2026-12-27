import SFT.Invariance.MarkedValue
import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.EndBlindBuildings
import SFT.Building.IndexGlueClose
import SFT.Perturbation.ProductPositionPart
import GWMemoir.General.EvaluationMaps

/-!
# The mean value at the marked points is sc-smooth

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 16.1.8.

Let `Φ : Q → V` be a smooth map into a vector space of finite dimension. For a building `α` let `markMean Φ α = ⅓ Σ Φ(u(z))`, the sum over the marked points `z`.

* `Building.Iso.markMean_eq`: it is invariant under isomorphisms; `markMeanC Φ`: the function on the space of the stable buildings; `Building.HasMarkValue.markMean_eq`: if there are three marked points with the value `q`, then the mean is `Φ(q)`.
* `ChartData.exists_markMean_glued`: in a chart it is a smooth function of finitely many bounded linear maps, since the marked points lie outside the discs.
* `markVal R Φ`: the mean value on the objects of a representative `R` of `∂̄_J̃`; it is a functor (`markVal_src_eq_tgt`). **`isScSmoothMap_markVal`**: it is sc-smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Building

/-- **The mean of the values of `Φ ∘ u` at the marked points.** -/
def markMean {k : ℕ} {δ : OrbitsStar H → ℝ} (Φ : Q → V) (α : Building H k δ) : V := (3 : ℝ)⁻¹ • ∑ᶠ x ∈ α.data.mark, Φ (α.data.u x)

theorem Iso.markMean_eq {k : ℕ} {δ : OrbitsStar H → ℝ} {α β : Building H k δ} (f : Iso α β) (Φ : Q → V) : β.markMean Φ = α.markMean Φ := by
  unfold markMean
  rw [← f.mark]
  refine (congrArg _ (finsum_mem_image (f := fun x => Φ (β.data.u x)) (g := f.φ.φ) f.φ.φ.injective.injOn)).trans ?_
  exact congrArg _ (finsum_mem_congr rfl fun x hx => congrArg Φ (f.comm_u x (notMem_punct_of_mark hx)))

theorem HasMarkValue.markMean_eq {k : ℕ} {δ : OrbitsStar H → ℝ} {α : Building H k δ} {q : Q} (h : α.HasMarkValue q) (h3 : α.data.mark.ncard = 3) (Φ : Q → V) : α.markMean Φ = Φ q := by
  have hf : α.data.mark.Finite := Set.finite_of_ncard_ne_zero (by rw [h3]; norm_num)
  unfold markMean
  rw [finsum_mem_congr rfl fun x hx => congrArg Φ (h x hx), finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const, ← ncard_eq_toFinset_card _ hf, h3, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

end Building

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The mean value on the space of the stable buildings.** -/
def markMeanC (Φ : Q → V) (z : BldSpace δ) : V := z.out.1.markMean Φ

theorem markMeanC_buildingClass (Φ : Q → V) (α : Building H 3 (δ.δ 0).δ) : markMeanC Φ (buildingClass δ α) = α.markMean Φ := by
  obtain ⟨f⟩ := (buildingClass_eq_iff (buildingClass δ α).out.2).1 (Quotient.out_eq (buildingClass δ α)).symm
  exact f.markMean_eq Φ

/-! ## 1. In a chart -/

namespace ChartData

variable {X : ChartData δ}

theorem mark_notMem_disc {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) : ∀ z ∈ X.B.punct, y ∉ (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 := fun _ hz h =>
  Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_mark (Or.inl hz)) h hy

variable (X) in
/-- `p ↦ ũ(y)`, the part in `ℝᴺ`, for a point `y`: a bounded linear map. -/
def markCLM (y : (NodedSurface.sigma X.Y).S) : X.Sp 0 →L[ℝ] RN X.N where
  toFun p := ((endSystem δ X.hB).ev (ℝ × RN X.N) (by norm_num) 0 y (ZSp.rest p.1.2.2)).2
  map_add' p q := congrArg Prod.snd (map_add ((endSystem δ X.hB).ev (ℝ × RN X.N) _ 0 y) (ZSp.rest p.1.2.2) (ZSp.rest q.1.2.2))
  map_smul' r p := congrArg Prod.snd (map_smul ((endSystem δ X.hB).ev (ℝ × RN X.N) _ 0 y) r (ZSp.rest p.1.2.2))
  cont := continuous_snd.comp (((endSystem δ X.hB).ev (ℝ × RN X.N) (by norm_num) 0 y).continuous.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))

theorem emb_glued_mark {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) : X.L.emb ((glued p hp).data.u (pr p y)) = markCLM X y p := by
  have hpu : y ∉ X.B.punct := Building.notMem_punct_of_mark (α := bld X.hB) hy
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1) (Or.inl (Or.inr hy))
  rw [emb_glued hp (MultiDisks.core_subset_dom hc) hpu]
  have h1 := glueAt_off X.hβ (X.𝓕.agrees_parO p) (mem_glueDom hp) (L := X.L) ((offGlued_iff (mem_glueDom hp)).2 hc) hpu
  refine (congrArg Prod.snd h1).trans ?_
  rw [mapOf_eq, stdMap_of_notMem _ (mark_notMem_disc hy), add_zero]
  rfl

/-- **The mean value in a chart** is a smooth function of finitely many bounded linear maps. -/
theorem exists_markMean_glued {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W) (T : X.Sp 0 →L[ℝ] W) (g : W → V), ContDiff ℝ ∞ g ∧
    ∀ (p : X.Sp 0) (hp : p ∈ X.O), (glued p hp).markMean Φ = g (T p) := by
  obtain ⟨F, hF, h1⟩ := exists_contDiff_extension (IsProperEmbedding.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion) hΦ
  have hfin := X.hB.finite_mark
  let _ := hfin.fintype
  refine ⟨X.B.mark → RN X.N, inferInstance, inferInstance, inferInstance, ContinuousLinearMap.pi fun y => markCLM X y.1, fun w => (3 : ℝ)⁻¹ • ∑ y, F (w y), contDiff_const.smul (ContDiff.sum fun y _ => hF.comp (contDiff_apply ℝ (RN X.N) y)), fun p hp => ?_⟩
  unfold Building.markMean
  refine congrArg _ ?_
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1)
  have hi : InjOn (pr p) X.B.mark := (MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)).mono fun y hy => hc (Or.inl (Or.inr hy))
  refine (finsum_mem_image (f := fun x => Φ ((glued p hp).data.u x)) (g := pr p) hi).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_coe_sort]
  refine Finset.sum_bij (fun y _ => ⟨y.1, hfin.mem_toFinset.1 y.2⟩) (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Subtype.ext (congrArg (fun c : X.B.mark => c.1) h)) (fun b _ => ⟨⟨b.1, hfin.mem_toFinset.2 b.2⟩, Finset.mem_univ _, rfl⟩) fun y _ => ?_
  exact (h1 _).symm.trans (congrArg F (emb_glued_mark hp (hfin.mem_toFinset.1 y.2)))

/-- **The mean value is sc-smooth in a chart.** -/
theorem isScSmoothMap_markMean {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) :
    X.polyfold.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{1}) fun x => ULift.up ((glued x.down.1 x.down.2).markMean Φ) := by
  obtain ⟨W, _, _, _, T, g, hg, h1⟩ := exists_markMean_glued (X := X) hΦ
  have h2 := isScSmoothMap_of_clm (I := 𝓘(ℝ, V)) Homeomorph.ulift.{1} X.isScRetract ⟨_, X.center_mem⟩ T isOpen_univ hg.contMDiff.contMDiffOn fun _ _ => mem_univ _
  exact h2.congr fun x _ => congrArg ULift.up (h1 _ x.down.2).symm

end ChartData

/-! ## 2. On a representative -/

section Rep

variable (R : CRRep δ) (Φ : Q → V)

/-- **The mean value on the objects of a representative of `∂̄_J̃`.** -/
def markVal (x : R.S.A.Obj) : ULift.{1} V := ULift.up (markMeanC Φ (R.g x))

theorem markVal_src_eq_tgt (φ : R.S.A.Mor) : markVal R Φ (R.S.A.X.src φ) = markVal R Φ (R.S.A.X.tgt φ) :=
  congrArg (fun z => ULift.up (markMeanC Φ z)) ((g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩))

variable {Φ}

/-- **The mean value at the marked points is sc-smooth.** -/
theorem isScSmoothMap_markVal (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) : R.S.A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{1}) (markVal R Φ) := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun x _ => ?_
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  refine ⟨T.V, T.iso.base.isOpen_source, T.mem, subset_univ _, ?_⟩
  refine (MPolyfold.IsScSmoothOn.comp (ChartData.isScSmoothMap_markMean (E := E) (X := T.i.X) hΦ) T.iso.base.isScSmoothOn (mapsTo_univ _ _)).congr fun y hy => congrArg ULift.up ?_
  exact (congrArg (markMeanC (E := E) Φ) (buildingClass_bld T hy).symm).trans (markMeanC_buildingClass (E := E) Φ (T.bld y)) |>.symm

end Rep

end SFT
