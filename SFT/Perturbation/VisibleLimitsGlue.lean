import SFT.Perturbation.VisibleLimitsIso
import SFT.Building.BuildingClosure

/-!
# Visible limits, 8: glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

* `exists_visSeq`: the construction of `VisSeq` from isomorphisms `f_n` of the domains which permute the pieces and the free special points in the same way for all `n`; `BuildingLim.exists_visSeq_refl`: an example.
* `hiddenPart`: the points of a glued building all representatives of which have depth `> ℓ`; `GlueSeq.seen`: if `ℓ_n → ∞`, then the points near a point which is not a puncture are not hidden.
* **`GlueSeq.exists_iso_of_visible`**: let `x_n → x₀` and `x'_n → x₀'` be data for the gluing of two buildings, whose glued buildings agree off the parts of depth `ℓ_n → ∞`. If the glued buildings of `x₀` and `x₀'` have the same numbers, then they are isomorphic.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

open BuildingData BuildingLim NodedSurface

variable {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

/-- **The construction of `VisSeq`.** -/
theorem exists_visSeq {κ : ℕ} {δ : OrbitsStar H → ℝ} (L : BuildingLim Φ B Bn) (L' : BuildingLim Φ' B' Bn') (hB : B.IsBuilding κ δ) (hB' : B'.IsBuilding κ δ)
    (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) (hBn : ∀ n, (Bn n).IsBuilding κ δ) (hBn' : ∀ n, (Bn' n).IsShape)
    (f : ∀ n, (NodedSurface.sigma (Z n)).Iso (NodedSurface.sigma (Z' n))) (hid : ∀ n, Set (NodedSurface.sigma (Z n)).S) (agree : ∀ n, AgreesAlong (f n) (Bn n) (Bn' n) (hid n))
    (seen : ∀ c t x, inc X c x ∉ B.punct → Near (Φ c) t x → ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ hid n) (e : I ≃ I') (he : ∀ n c y, ((f n).φ (inc (Z n) c y)).1 = e c)
    (τ : ∀ c, (X c).S → (X' (e c)).S) (hτ : ∀ c z, inc X c z ∈ B.free → inc X' (e c) (τ c z) ∈ B'.free)
    (hτ' : ∀ n c z, inc X c z ∈ B.free → (f n).φ (inc (Z n) c (L.tr n c z)) = inc (Z' n) (e c) (L'.tr n (e c) (τ c z))) :
    Nonempty (VisSeq κ δ L L' I) := by
  choose φ hφ using fun n c => (f n).exists_piece (c := c) (c' := e c) (he n c)
  have hfree : ∀ n x, (f n).φ x ∈ (Bn' n).free ↔ x ∈ (Bn n).free := fun n x => or_congr (or_congr ((agree n).neg x) ((agree n).mark x)) ((agree n).pos x)
  have htr' : ∀ n c z, inc X' c z ∈ B'.free → inc (Z' n) c (L'.tr n c z) ∈ (Bn' n).free := fun n c z h => by
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl ((L'.neg_iff n c _).2 ⟨z, h, rfl⟩))
    · exact Or.inl (Or.inr ((L'.mark_iff n c _).2 ⟨z, h, rfl⟩))
    · exact Or.inr ((L'.pos_iff n c _).2 ⟨z, h, rfl⟩)
  have hfin : ∀ c, Finite {z : (X c).S | inc X c z ∈ B.free} := fun c =>
    ((hB.finite_special.subset subset_union_left).preimage (inc_injective X c).injOn : {z : (X c).S | inc X c z ∈ B.free}.Finite).to_subtype
  obtain ⟨n₀⟩ : Nonempty ι := 𝒰.neBot.nonempty
  let μ : ∀ c, Fin (Nat.card {z : (X c).S | inc X c z ∈ B.free}) ↪ (X c).S := fun c =>
    (Finite.equivFin {z : (X c).S | inc X c z ∈ B.free}).symm.toEmbedding.trans (Embedding.subtype _)
  have hμ : ∀ c z, z ∈ range (μ c) ↔ inc X c z ∈ B.free := fun c z => by
    constructor
    · rintro ⟨i, rfl⟩; exact ((Finite.equivFin {z : (X c).S | inc X c z ∈ B.free}).symm i).2
    · intro h
      exact ⟨Finite.equivFin {z : (X c).S | inc X c z ∈ B.free} ⟨z, h⟩, congrArg Subtype.val ((Finite.equivFin {z : (X c).S | inc X c z ∈ B.free}).symm_apply_apply ⟨z, h⟩)⟩
  have hμ' : ∀ c i, inc X c (μ c i) ∈ B.free := fun c i => (hμ c _).1 ⟨i, rfl⟩
  have hinj : ∀ c, Injective fun i => τ c (μ c i) := fun c i i' h => by
    have h1 := (hτ' n₀ c _ (hμ' c i)).trans ((congrArg (fun z => inc (Z' n₀) (e c) (L'.tr n₀ (e c) z)) h).trans (hτ' n₀ c _ (hμ' c i')).symm)
    exact (μ c).injective (L.tr_inj n₀ c (hμ' c i) (hμ' c i') (inc_injective _ _ ((f n₀).φ.injective h1)))
  refine ⟨{
    isBuilding := hB
    isBuilding' := hB'
    three_le := hκ
    pos := hδ
    isBuildingN := hBn
    isShape' := hBn'
    p := Equiv.refl I
    p' := e
    f := f
    φ := φ
    f_inc := hφ
    hid := hid
    agree := agree
    seen := seen
    m := fun c => Nat.card {z : (X c).S | inc X c z ∈ B.free}
    μ := μ
    μ' := fun c => ⟨fun i => τ c (μ c i), hinj c⟩
    mem_μ := hμ
    mem_μ' := fun c z => ?_
    tr_μ := fun n c i => ?_ }⟩
  · constructor
    · rintro ⟨i, rfl⟩; exact hτ c _ (hμ' c i)
    · intro h
      obtain ⟨x, (hx : (φ n₀ c).φ x = L'.tr n₀ (e c) z)⟩ := (φ n₀ c).φ.surjective (L'.tr n₀ (e c) z)
      have h1 : inc (Z n₀) c x ∈ (Bn n₀).free := by
        rw [← hfree, show (f n₀).φ (inc (Z n₀) c x) = inc (Z' n₀) (e c) ((φ n₀ c).φ x) from hφ n₀ c x, hx]; exact htr' n₀ _ _ h
      obtain ⟨y, hy, h2⟩ : ∃ y, inc X c y ∈ B.free ∧ L.tr n₀ c y = x := by
        rcases h1 with (h1 | h1) | h1
        · obtain ⟨y, a, b⟩ := (L.neg_iff n₀ c _).1 h1; exact ⟨y, Or.inl (Or.inl a), b⟩
        · obtain ⟨y, a, b⟩ := (L.mark_iff n₀ c _).1 h1; exact ⟨y, Or.inl (Or.inr a), b⟩
        · obtain ⟨y, a, b⟩ := (L.pos_iff n₀ c _).1 h1; exact ⟨y, Or.inr a, b⟩
      obtain ⟨i, rfl⟩ := (hμ c y).2 hy
      refine ⟨i, L'.tr_inj n₀ (e c) (hτ c _ hy) h ?_⟩
      have h3 := hτ' n₀ c _ hy
      rw [h2, show (f n₀).φ (inc (Z n₀) c x) = inc (Z' n₀) (e c) ((φ n₀ c).φ x) from hφ n₀ c x, hx] at h3
      exact (inc_injective _ _ h3).symm
  · exact inc_injective _ _ ((hφ n c _).symm.trans (hτ' n c _ (hμ' c i)))

/-- **An example**: the identities of a convergent sequence. -/
theorem BuildingLim.exists_visSeq_refl {κ : ℕ} {δ : OrbitsStar H → ℝ} (L : BuildingLim Φ B Bn) (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o)
    (hBn : ∀ n, (Bn n).IsBuilding κ δ) : Nonempty (VisSeq κ δ L L I) :=
  exists_visSeq L L hB hB hκ hδ hBn (fun n => (hBn n).isShape) (fun _ => NodedSurface.Iso.refl _) (fun _ => ∅) (fun _ => AgreesAlong.refl _ _) (fun _ _ _ _ _ => Eventually.of_forall fun _ => notMem_empty _) (Equiv.refl I)
    (fun _ _ _ => rfl) (fun _ z => z) (fun _ _ h => h) fun _ _ _ _ => rfl

/-! ## 2. Glued buildings -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}
  {ι : Type} {𝒰 : Ultrafilter ι} {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0}

/-- **The hidden part** of the glued surface of `y`: the points all representatives of which lie in the parts `{s > ℓ}` of the discs at the punctures. -/
def hiddenPart (𝔅 : BuildingDisks B) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (y : (GSp δ hB N) 0) (ℓ : ℝ) : Set (MultiDisks.glued 𝔅.𝒟 (gluePar y) hk).S :=
  {ζ | ∀ p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar y), MultiDisks.proj 𝔅.𝒟 (gluePar y) hk p = ζ → p ∈ discPart 𝔅.chart B.punct ℓ}

/-- **Points near a point which is not a puncture are not hidden**, for depths `ℓ_n → ∞`. -/
theorem GlueSeq.seen (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) {c : I} {t : ∀ n, (𝔅.𝒟 c).Glued (gluePar (x n) c)} {ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)} {p : (Y c).S} {q : ι → (Y c).S}
    (hl : IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q) (hξ : (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∉ (glueBuilding β 𝔅 L hk₀ x₀).punct) :
    ∀ᶠ n in 𝒰, (⟨c, t n⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) ∉ hiddenPart 𝔅 (hkk n) (x n) (ℓ n) := by
  have hp : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := mt (S.mem_punct_iff hl).2 hξ
  have h1 : Tendsto (fun n => (⟨c, q n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 ⟨c, p⟩) := tendsto_inc hl.lim
  have h2 : ∀ z ∈ B.punct, ∀ᶠ n in 𝒰, ¬ ((⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.chart z).source ∧ ‖𝔅.chart z ⟨c, q n⟩‖ < Real.exp (-2 * Real.pi * ℓ n)) := fun z hz => by
    obtain ⟨U, V, hU, hV, hzU, hpV, hd⟩ := t2_separation (show z ≠ ⟨c, p⟩ from fun h => hp (h ▸ hz))
    obtain ⟨L₀, h3⟩ := exists_disc_subset (BuildingDisks.chart_hol (𝔅 := 𝔅) z) (hU.mem_nhds hzU)
    filter_upwards [h1.eventually (hV.mem_nhds hpV), hℓ.eventually_ge_atTop L₀] with n a b ⟨e, g⟩
    refine disjoint_left.1 hd (h3 _ e (g.trans_le (Real.exp_le_exp.2 ?_))) a
    nlinarith [Real.pi_pos]
  filter_upwards [hl.eq, hl.mem, (hB.finite_punct.eventually_all).2 h2] with n a b e h4
  obtain ⟨z, hz, h5⟩ := h4 ⟨c, q n⟩ b (congrArg (Sigma.mk c) a.symm)
  exact e z hz h5

variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {N' : ℕ}
  {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {β' : ℝ → ℝ} {𝔅' : BuildingDisks B'} {L' : BaseLoops B' N'}
  {k₀' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {hk₀' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k₀' c)}
  {kk' : ι → ∀ c, AlmostComplexStructure E2 (Y' c).S} {hkk' : ∀ n c, (𝔅'.𝒟 c).AgreesOn (kk' n c)} {x' : ι → (GSp δ hB' N') 0} {x₀' : (GSp δ hB' N') 0}

/-- The case that the isomorphisms permute the pieces and the free special points in the same way for all `n`. -/
theorem GlueSeq.exists_iso_of_visible_const [T2Space Q] [CompactSpace Q] (hβ : Neck.IsCutoff β) (hβ' : Neck.IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ)
    (hn : ∀ n, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ) (hn' : ∀ n, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ) {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop)
    (f : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)))
    (agree : ∀ n, AgreesAlong (f n) (glueBuilding β 𝔅 L (hkk n) (x n)) (glueBuilding β' 𝔅' L' (hkk' n) (x' n)) (hiddenPart 𝔅 (hkk n) (x n) (ℓ n)))
    (e : I ≃ I') (he : ∀ n c y, ((f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = e c)
    (σ : B.free → B'.free) (hσ : ∀ n p, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (σ p).1)
    (hinv : (glueBuilding β' 𝔅' L' hk₀' x₀').partInv univ = (glueBuilding β 𝔅 L hk₀ x₀).partInv univ) (hneg : (glueBuilding β' 𝔅' L' hk₀' x₀').neg.ncard = (glueBuilding β 𝔅 L hk₀ x₀).neg.ncard) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀'), (glueBuilding β 𝔅 L hk₀ x₀).Rel ((glueBuilding β' 𝔅' L' hk₀' x₀').pull F) := by
  obtain ⟨Φ, Λ, a1, a2, -, a4, a5⟩ := S.exists_buildingLim hβ
  obtain ⟨Φ', Λ', a1', a2', -, a4', a5'⟩ := S'.exists_buildingLim hβ'
  have hτ : ∀ c (z : ((𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c)).S), inc (fun c => (𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c)) c z ∈ (glueBuilding β 𝔅 L hk₀ x₀).free →
      ∃ z' : ((𝔅'.𝒟 (e c)).glueC (gluePar x₀' (e c)) (k₀' (e c)) (hk₀' (e c))).S,
        inc (fun c => (𝔅'.𝒟 c).glueC (gluePar x₀' c) (k₀' c) (hk₀' c)) (e c) z' ∈ (glueBuilding β' 𝔅' L' hk₀' x₀').free ∧
        ∀ n, (f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c (Λ.tr n c z)) =
          inc (fun c => (𝔅'.𝒟 c).glueC (gluePar (x' n) c) (kk' n c) (hkk' n c)) (e c) (Λ'.tr n (e c) z') := fun c z hz => by
    obtain ⟨⟨c₁, p⟩, hp, hpz⟩ := mem_glue_free.1 hz
    obtain rfl : c₁ = c := congrArg Sigma.fst hpz
    obtain rfl : (𝔅.𝒟 c₁).proj (gluePar x₀ c₁) p = z := sigma_mk_injective (β := fun c => (𝔅.𝒟 c).Glued (gluePar x₀ c)) hpz
    obtain ⟨⟨c', p'⟩, hp', h1⟩ : ∃ w : (NodedSurface.sigma Y').S, w ∈ B'.free ∧ ∀ n, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) ⟨c₁, p⟩) =
        MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) w := ⟨(σ ⟨_, hp⟩).1, (σ ⟨_, hp⟩).2, fun n => hσ n ⟨_, hp⟩⟩
    obtain ⟨n₀⟩ : Nonempty ι := 𝒰.neBot.nonempty
    obtain rfl : c' = e c₁ := (congrArg Sigma.fst (h1 n₀)).symm.trans (he n₀ c₁ _)
    refine ⟨(𝔅'.𝒟 (e c₁)).proj (gluePar x₀' (e c₁)) p', mem_glue_free.2 ⟨_, hp', rfl⟩, fun n => ?_⟩
    rw [a2 n _ _ hp, a2' n _ _ hp']
    exact h1 n
  choose! τ hτ1 hτ2 using hτ
  obtain ⟨T⟩ := exists_visSeq Λ Λ' h₀ h₀' le_rfl (δ.δ 0).pos hn (fun n => (hn' n).isShape) f (fun n => hiddenPart 𝔅 (hkk n) (x n) (ℓ n)) agree (fun c t ξ hξ ht => by
    obtain ⟨p, q, hl⟩ := exists_isLift (S.tendsto.gluePar S.mem₀ S.mem c) (Φ c) (a1 c) (a4 c) (a5 c) ht
    exact S.seen hℓ hl hξ) e he τ hτ1 fun n c z hz => hτ2 c z hz n
  exact T.exists_iso (S.angleLim Φ a4 a5) (S'.angleLim Φ' a4' a5') hinv hneg

/-- **Glued buildings which agree off the parts of depth `ℓ_n → ∞`**: if the limits have the same numbers, then they are isomorphic. -/
theorem GlueSeq.exists_iso_of_visible [T2Space Q] [CompactSpace Q] (hβ : Neck.IsCutoff β) (hβ' : Neck.IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ) {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop)
    (h : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ ∧
      ∃ f : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)),
        AgreesAlong f (glueBuilding β 𝔅 L (hkk n) (x n)) (glueBuilding β' 𝔅' L' (hkk' n) (x' n)) (hiddenPart 𝔅 (hkk n) (x n) (ℓ n)))
    (hinv : (glueBuilding β' 𝔅' L' hk₀' x₀').partInv univ = (glueBuilding β 𝔅 L hk₀ x₀).partInv univ) (hneg : (glueBuilding β' 𝔅' L' hk₀' x₀').neg.ncard = (glueBuilding β 𝔅 L hk₀ x₀).neg.ncard) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀'), (glueBuilding β 𝔅 L hk₀ x₀).Rel ((glueBuilding β' 𝔅' L' hk₀' x₀').pull F) := by
  classical
  have : Finite B.free := (hB.finite_special.subset subset_union_left).to_subtype
  have : Finite B'.free := (hB'.finite_special.subset subset_union_left).to_subtype
  have : Finite (B.free → B'.free) := Pi.finite
  -- the permutations are constant on a set of the ultrafilter
  set G : (I ≃ I') × (B.free → B'.free) → ι → Prop := fun j n => (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ ∧
      ∃ f : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)),
        AgreesAlong f (glueBuilding β 𝔅 L (hkk n) (x n)) (glueBuilding β' 𝔅' L' (hkk' n) (x' n)) (hiddenPart 𝔅 (hkk n) (x n) (ℓ n)) ∧ (∀ c y, (f.φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = j.1 c) ∧
        ∀ p, f.φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (j.2 p).1 with hG
  have h1 : ∀ᶠ n in 𝒰, ∃ j, G j n := by
    filter_upwards [h] with n ⟨b1, b2, f, hf⟩
    obtain ⟨e, g, hg⟩ := f.exists_pieces
    have h2 : ∀ p : B.free, ∃ p' : B'.free, f.φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) p'.1 := fun p => by
      have h3 : MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1 ∈ (glueBuilding β 𝔅 L (hkk n) (x n)).free := mem_glue_free.2 ⟨_, p.2, rfl⟩
      have h4 : f.φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) ∈ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).free := (or_congr (or_congr (hf.neg _) (hf.mark _)) (hf.pos _)).2 h3
      obtain ⟨p', h5, h6⟩ := mem_glue_free.1 h4
      exact ⟨⟨p', h5⟩, h6.symm⟩
    choose σ hσ using h2
    exact ⟨(e, σ), b1, b2, f, hf, fun c y => congrArg Sigma.fst (hg c y), hσ⟩
  obtain ⟨⟨e, σ⟩, h2⟩ := Ultrafilter.eventually_exists_iff.1 h1
  obtain ⟨n₀, hn₀⟩ := h2.exists
  set r : ι → ι := fun n => if G (e, σ) n then n else n₀ with hr
  have hrG : ∀ n, G (e, σ) (r n) := fun n => by
    by_cases h : G (e, σ) n
    · simp only [hr, if_pos h]; exact h
    · simp only [hr, if_neg h]; exact hn₀
  have hrn : ∀ᶠ n in 𝒰, r n = n := h2.mono fun n h => if_pos h
  choose g1 g2 f g3 g4 g5 using hrG
  exact (S.reindex hrn).exists_iso_of_visible_const hβ hβ' (S'.reindex hrn) h₀ h₀' g1 g2 (ℓ := fun n => ℓ (r n)) (hℓ.congr' (hrn.mono fun n h => (congrArg ℓ h).symm)) f g3 e g4 σ g5 hinv hneg

end Glue

end SFT
