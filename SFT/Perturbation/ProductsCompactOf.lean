/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.PiecesNearSolutions
import SFT.Perturbation.InductionTheorem

/-!
# Compactness of the products of solutions, from the interleaving of the limits

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

* `PiecesInterleave δ`: the statement that buildings with holomorphic trivial cylinders converge if their pieces converge. The limit is composed of the pieces of the limits and of trivial cylinders;
* `KeysInterleave δ K`: the same statement for keys of the parts; `PiecesInterleave.keys`: for the classes it follows from `PiecesInterleave δ`;
* `pieces_of_mem_sols`: the parts of a solution are solutions;
* **`productsCompact_of_interleave`**: `KeysInterleave δ K` implies `ProductsCompact K R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable (δ) in
/-- **The interleaving of limits**: let `α_i` be buildings of the class `a` with holomorphic trivial cylinders and with the same finite set `K` of pieces, and let the pieces with the index `c` converge to `y_c`, where the trivial cylinders of `y_c` are holomorphic. Then the `α_i` converge to a building `p` of the class `a` with holomorphic trivial cylinders and at least as many floors, and every piece of `p` is a piece of one of the `y_c`. No equation is assumed for the pieces.

*What a proof uses.* The number of the punctures of the pieces is constant for large `i`, so the floors and the matchings are constant for the ultrafilter; the relative shifts of the pieces converge in `[-∞, ∞]` and give the floors of `p`; over the intervals of lengths which tend to `∞` trivial cylinders are inserted. -/
def PiecesInterleave : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop → ∀ (a : BClass H) (α : ℕ → Building H 3 (δ.δ 0).δ), (∀ i, (α i).CylHolomorphic) → (∀ i, (α i).cls = a) →
    ∀ (K : Type) [Finite K] (e : ∀ i, K ≃ (α i).floorPieces) (y : K → Building H 3 (δ.δ 0).δ), (∀ c, (y c).CylHolomorphic) →
      (∀ c, Tendsto (fun i => bldClass ((α i).piece (e i c))) 𝒰 (𝓝 (bldClass (y c)))) →
        ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ p.cls = a ∧ (∀ᶠ i in 𝒰, (α i).data.top ≤ p.data.top) ∧
          ∀ b : p.floorPieces, ∃ (c : K) (b' : (y c).floorPieces), buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b')

variable (δ) in
/-- **The interleaving of limits for keys**, as `PiecesInterleave`: the buildings `α_i` have the key `a`, the parts with the index `c` have the key `k_c` for all `i`, and their limit `y_c` has the key `k_c` too. Then the limit `p` has the key `a`, and every part of `p` is a part of one of the `y_c`, with the same key. -/
def KeysInterleave (K' : Type) [DataKeys δ K'] : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop → ∀ (a : K') (α : ℕ → Building H 3 (δ.δ 0).δ), (∀ i, (α i).CylHolomorphic) → (∀ i, DataKeys.Mem a (α i)) →
    ∀ (K : Type) [Finite K] (e : ∀ i, K ≃ (DataKeys.part a (α i)).idx) (k : K → K') (_ : ∀ i c, DataKeys.key a (α i) (e i c) = k c) (y : K → Building H 3 (δ.δ 0).δ), (∀ c, (y c).CylHolomorphic) → (∀ c, DataKeys.Mem (k c) (y c)) →
      (∀ c, Tendsto (fun i => letI := DataKeys.part a (α i); bldClass ((α i).piece (e i c))) 𝒰 (𝓝 (bldClass (y c)))) →
        ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ DataKeys.Mem a p ∧ (∀ᶠ i in 𝒰, (α i).data.top ≤ p.data.top) ∧
          ∀ b : (DataKeys.part a p).idx, ∃ (c : K) (b' : (DataKeys.part (k c) (y c)).idx), buildingClass δ (letI := DataKeys.part a p; p.piece b) = buildingClass δ (letI := DataKeys.part (k c) (y c); (y c).piece b') ∧ DataKeys.key a p b = DataKeys.key (k c) (y c) b'

/-- For the classes as keys this is `PiecesInterleave`. -/
theorem PiecesInterleave.keys (h : PiecesInterleave δ) : KeysInterleave δ (BClass H) := fun 𝒰 h𝒰 a α h1 h2 K _ e _ _ y h4 _ h6 => by
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := h 𝒰 h𝒰 a α h1 h2 K e y h4 h6
  refine ⟨p, p1, p2, p3, p4, fun b => ?_⟩
  obtain ⟨c, b', h7⟩ := p5 b
  obtain ⟨f⟩ := buildingClass_eq.1 h7
  exact ⟨c, b', h7, (cls_eq_of_iso f).symm⟩

/-- **The parts of a solution are solutions**, and its trivial cylinders are holomorphic, (I3). -/
theorem pieces_of_mem_sols {K' : Type} [DataKeys δ K'] {R : CRRep δ} {ρ : EndStraightening H} {𝒟 : K' → ClassData δ} {a : K'} {α : Building H 3 (δ.δ 0).δ} {t : ℝ} (hα : DataKeys.Mem a α) (hg : IsGood R ρ 𝒟 a) (h : (buildingClass δ α, t) ∈ (𝒟 a).sols) :
    α.CylHolomorphic ∧ letI := DataKeys.part a α; ∀ p : α.floorPieces, (buildingClass δ (α.piece p), t) ∈ (𝒟 (DataKeys.key a α p)).sols := by
  by_cases hct : DataKeys.free (δ := δ) a ∧ α.data.top = 0
  · obtain ⟨hc, ht⟩ := hct
    refine ⟨fun x hx => absurd hx (DataKeys.not_isTrivialCyl a α hα hc ht x), fun p => ?_⟩
    obtain ⟨h1, f, -⟩ := DataKeys.piece_iso a α hα hc ht p
    rwa [buildingClass_eq.2 ⟨f⟩, h1]
  · have ht : DataKeys.free (δ := δ) a → 1 ≤ α.data.top := fun hc => Nat.one_le_iff_ne_zero.2 fun ht => hct ⟨hc, ht⟩
    have h1 : (buildingClass δ α, t) ∈ prodSols 𝒟 a := by
      by_cases hc : DataKeys.free (δ := δ) a
      · rw [← hg.sols_conn hc]
        exact ⟨h, ht hc⟩
      · rwa [← hg.sols_not hc]
    exact (mem_prodSols.1 h1).2.2

theorem card_fiber_map {T L : Type*} [Fintype T] [DecidableEq L] (g : T → L) (o : L) [Fintype {x // g x = o}] : Fintype.card {x // g x = o} = ((Finset.univ : Finset T).val.map g).count o := by
  rw [Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm (a := o)]
  rfl

/-- Two finite families with the same multiset of values are in bijection, by a bijection which preserves the values. -/
theorem exists_equiv_of_map {S S' L : Type*} [Fintype S] [Fintype S'] {f : S → L} {f' : S' → L} (h : (Finset.univ : Finset S).val.map f = (Finset.univ : Finset S').val.map f') : ∃ e : S ≃ S', ∀ x, f x = f' (e x) := by
  classical
  let e := Equiv.ofFiberEquiv (f := f) (g := f') fun o => Fintype.equivOfCardEq ((card_fiber_map f o).trans ((congrArg _ h).trans (card_fiber_map f' o).symm))
  exact ⟨e, fun x => (Equiv.ofFiberEquiv_map (f := f) (g := f') _ x).symm⟩

/-- **The set of the products of solutions is compact** (F1.3), from the interleaving of the limits. -/
theorem productsCompact_of_interleave {K' : Type} [DataKeys δ K'] (R : CRRep δ) (hI : KeysInterleave δ K') : ProductsCompact K' R := by
  classical
  intro hc 𝒟 a hg
  have : TopologicalSpace.MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  let _ := TopologicalSpace.metrizableSpaceMetric (BldSpace δ)
  refine IsSeqCompact.isCompact fun q hq => ?_
  have h1 : ∀ i, ∃ (α : Building H 3 (δ.δ 0).δ) (t : ℝ), q i = (bldClass α, t) := fun i => by
    obtain ⟨α, hα⟩ := exists_buildingClass (q i).1
    exact ⟨α, (q i).2, Prod.ext hα.symm rfl⟩
  choose α t hqi using h1
  have hp : ∀ i, (buildingClass δ (α i), t i) ∈ prodSols 𝒟 a := fun i => hqi i ▸ hq i
  letI I : ∀ i, (α i).Partition := fun i => DataKeys.part a (α i)
  -- the keys of the parts are constant
  obtain ⟨m, hm⟩ := exists_eventually_eq (hyperfilter ℕ) (DataKeys.finite_keys hc a) (f := fun i => (Finset.univ : Finset (α i).floorPieces).val.map (DataKeys.key a (α i))) fun i =>
    ⟨α i, (mem_prodSols.1 (hp i)).1, fun c => (hg.isGood_piece hc (hp i) c).1, rfl⟩
  obtain ⟨φ, hφ, hφm⟩ := Filter.extraction_of_frequently_atTop (hm.frequently.filter_mono Nat.hyperfilter_le_atTop)
  let K := (α (φ 0)).floorPieces
  let b : K → K' := fun c => DataKeys.key a (α (φ 0)) c
  have h2 : ∀ i, ∃ e : K ≃ (α (φ i)).floorPieces, ∀ c, b c = DataKeys.key a (α (φ i)) (e c) := fun i => exists_equiv_of_map ((hφm 0).trans (hφm i).symm)
  choose e he using h2
  have hgood : ∀ c, IsGood R stdRho 𝒟 (b c) := fun c => (hg.isGood_piece hc (hp (φ 0)) c).2.2
  -- the limits of the pieces
  have h3 : ∀ c, ∃ (y : Building H 3 (δ.δ 0).δ) (s : ℝ), (bldClass y, s) ∈ (𝒟 (b c)).sols ∧ Tendsto (fun i => (bldClass ((α (φ i)).piece (e i c)), t (φ i))) (hyperfilter ℕ) (𝓝 (bldClass y, s)) := fun c => by
    let w : ℕ → BldSpace δ × ℝ := fun i => (bldClass ((α (φ i)).piece (e i c)), t (φ i))
    have h4 : ∀ i, w i ∈ (𝒟 (b c)).sols := fun i => by
      rw [he i c]; exact (mem_prodSols.1 (hp (φ i))).2.2.2 (e i c)
    have h5 : ∀ᶠ v in (((hyperfilter ℕ).map w : Ultrafilter _) : Filter (BldSpace δ × ℝ)), v ∈ (𝒟 (b c)).sols := eventually_map.2 (Eventually.of_forall h4)
    obtain ⟨⟨z, s⟩, hz, hzl⟩ := (hgood c).compact.ultrafilter_le_nhds ((hyperfilter ℕ).map w) (le_principal_iff.2 h5)
    obtain ⟨y, rfl⟩ := exists_buildingClass z
    exact ⟨y, s, hz, hzl⟩
  choose y s hy hyl using h3
  have hcls : ∀ c, DataKeys.Mem (b c) (y c) := fun c => (DataKeys.mem_memSet _ _).1 ((hgood c).sub_class ((hgood c).sub (hy c).1))
  have hyl1 : ∀ c, Tendsto (fun i => bldClass ((α (φ i)).piece (e i c))) (hyperfilter ℕ) (𝓝 (bldClass (y c))) := fun c => (continuous_fst.tendsto (bldClass (y c), s c)).comp (hyl c)
  have hyl2 : ∀ c, Tendsto (fun i => t (φ i)) (hyperfilter ℕ) (𝓝 (s c)) := fun c => (continuous_snd.tendsto (bldClass (y c), s c)).comp (hyl c)
  let c₀ : K := Classical.arbitrary _
  have hs : ∀ c, s c = s c₀ := fun c => tendsto_nhds_unique (hyl2 c) (hyl2 c₀)
  have hsol : ∀ c, (y c).CylHolomorphic ∧ letI := DataKeys.part (b c) (y c); ∀ b' : (y c).floorPieces, (buildingClass δ ((y c).piece b'), s c₀) ∈ (𝒟 (DataKeys.key (b c) (y c) b')).sols := fun c =>
    pieces_of_mem_sols (R := R) (ρ := stdRho) (hcls c) (hgood c) (hs c ▸ hy c)
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := hI (hyperfilter ℕ) Nat.hyperfilter_le_atTop a (fun i => α (φ i)) (fun i => (mem_prodSols.1 (hp (φ i))).2.2.1) (fun i => (mem_prodSols.1 (hp (φ i))).1) K e b (fun i c => (he i c).symm) y (fun c => (hsol c).1) hcls hyl1
  have hpm : (buildingClass δ p, s c₀) ∈ prodSols 𝒟 a := by
    refine mem_prodSols.2 ⟨p3, fun ha => ?_, p2, fun d => ?_⟩
    · obtain ⟨i, hi⟩ := p4.exists
      exact ((mem_prodSols.1 (hp (φ i))).2.1 ha).trans hi
    · obtain ⟨c, b', h4, h5⟩ := p5 d
      rw [h4, h5]
      exact (hsol c).2 b'
  have hql : Tendsto (fun i => q (φ i)) (hyperfilter ℕ) (𝓝 (bldClass p, s c₀)) := (p1.prodMk_nhds (hyl2 c₀)).congr fun i => (hqi (φ i)).symm
  obtain ⟨ψ, hψ, hψl⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq (hql.mapClusterPt.mono Nat.hyperfilter_le_atTop)
  exact ⟨_, hpm, φ ∘ ψ, hφ.comp hψ, hψl⟩

end SFT
