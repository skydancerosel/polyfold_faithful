import SFT.Perturbation.VisibleLimitsGlue

/-!
# Visible limits, 11: the limit of the maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

The theorems on the uniqueness of visible limits with the information on the maps: the isomorphism of the limits is the limit of the maps `f_n`, at the points which are neither nodes nor punctures, and the same holds for the inverse maps.

* `exists_visSeq_f`: the construction of `VisSeq` with given maps `f_n`;
* `VisSeq.exists_iso_lim`: the isomorphism `G` of the limits; if `f_n(t_n)` converges to `G(ξ)`, then `t_n` converges to `ξ`;
* **`GlueSeq.exists_iso_of_visible_lift`**: let the glued buildings of `x_n → x₀` and `x'_n → x₀'` agree off the parts of depth `ℓ_n → ∞`, by maps `f_n`. There is an isomorphism `F` of the limits, such that for points `y'_n → y'`, `y'` neither a node nor a puncture, there are points `y_n` which converge to a point over `F⁻¹[y']`, with `f_n([y_n]) = [y'_n]`.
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

/-- **The construction of `VisSeq`**, with the given maps. -/
theorem exists_visSeq_f {κ : ℕ} {δ : OrbitsStar H → ℝ} (L : BuildingLim Φ B Bn) (L' : BuildingLim Φ' B' Bn') (hB : B.IsBuilding κ δ) (hB' : B'.IsBuilding κ δ)
    (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) (hBn : ∀ n, (Bn n).IsBuilding κ δ) (hBn' : ∀ n, (Bn' n).IsShape)
    (f : ∀ n, (NodedSurface.sigma (Z n)).Iso (NodedSurface.sigma (Z' n))) (hid : ∀ n, Set (NodedSurface.sigma (Z n)).S) (agree : ∀ n, AgreesAlong (f n) (Bn n) (Bn' n) (hid n))
    (seen : ∀ c t x, inc X c x ∉ B.punct → Near (Φ c) t x → ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ hid n) (e : I ≃ I') (he : ∀ n c y, ((f n).φ (inc (Z n) c y)).1 = e c)
    (τ : ∀ c, (X c).S → (X' (e c)).S) (hτ : ∀ c z, inc X c z ∈ B.free → inc X' (e c) (τ c z) ∈ B'.free)
    (hτ' : ∀ n c z, inc X c z ∈ B.free → (f n).φ (inc (Z n) c (L.tr n c z)) = inc (Z' n) (e c) (L'.tr n (e c) (τ c z))) :
    ∃ S : VisSeq κ δ L L' I, S.f = f := by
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
    tr_μ := fun n c i => ?_ }, rfl⟩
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

namespace VisSeq

variable (S : VisSeq κ δ L L' J) {j : J}

variable [T2Space Q] [CompactSpace Q]

/-- **The isomorphism of the limits is the limit of the maps**, and the inverse maps converge as well. -/
theorem exists_iso_lim (A : AngleLim Φ B Bn) (A' : AngleLim Φ' B' Bn') (hinv : B'.partInv univ = B.partInv univ) (hneg : B'.neg.ncard = B.neg.ncard) :
    ∃ G : (NodedSurface.sigma X).Iso (NodedSurface.sigma X'), B.Rel (B'.pull G) ∧ ∀ j (t' : ∀ n, (Z' n (S.p' j)).S) (ξ' : (X' (S.p' j)).S), ξ' ∉ General.nodalPts (X' (S.p' j)) → inc X' (S.p' j) ξ' ∉ B'.punct →
      (Φ' (S.p' j)).Lim t' ξ' → ∃ ξ, G.φ (inc X (S.p j) ξ) = inc X' (S.p' j) ξ' ∧ (Φ (S.p j)).Lim (fun n => (S.φ n j).symm.φ (t' n)) ξ := by
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  have hκ := S.three_le
  have hδ := S.pos
  obtain ⟨e, F, ν, d, hF, h1, h2, h3, h4, h5⟩ := S.exists_regEmb
  have hsurj := hF.surjective hB hB' hκ hδ hinv hneg
  obtain ⟨htop, hν⟩ := hF.top_eq hB hB' hκ hδ hinv
  have hfl : ∀ z, B'.floor (F z) = B.floor z := fun z => (hF.floor hB hB' z).trans (hν _ (hB.floor_le z))
  have hes : ∀ j, Surjective (e j) := fun j q' => by
    obtain ⟨z, hz⟩ := hsurj (inc X' (S.p' j) q')
    obtain ⟨j', q, rfl⟩ := S.exists_inc z
    rw [h1] at hz
    obtain rfl : j' = j := S.p'.injective (congrArg Sigma.fst hz)
    exact ⟨q, inc_injective X' _ hz⟩
  let eh : ∀ j, (X (S.p j)).S ≃ₜ (X' (S.p' j)).S := fun j => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (e j) ⟨h4 j, hes j⟩) (h3 j)
  choose φ₀ k1 k2 using fun j => S.exists_isoLim j (eh j) (h2 j) (h5 j)
  obtain ⟨G, hG⟩ := exists_sigmaIso S.p S.p' φ₀
  have hGF : ∀ z, G.φ z = F z := fun z => by
    obtain ⟨j, q, rfl⟩ := S.exists_inc z
    rw [hG, h1, k1]; rfl
  have hfl' : (B'.pull G).floor = B.floor := funext fun z => (congrArg B'.floor (hGF z)).trans (hfl z)
  have hif : (B'.pull G).IsIface = B.IsIface := by funext z z'; simp only [BuildingData.IsIface, hfl']
  refine ⟨G, ?_, fun j t' ξ' k3 k4 k6 => by
    obtain ⟨ξ, rfl⟩ := hes j ξ'
    have k7 : ξ ∈ S.reg j := (h5 j ξ).1 ⟨k3, k4⟩
    refine ⟨ξ, (hGF _).trans (h1 j ξ), S.lim_symm k7 ?_⟩
    rwa [← h2 j k7]⟩
  refine ⟨Set.ext fun z => ?_, Set.ext fun z => ?_, Set.ext fun z => ?_, hfl', ?_, fun z hz => ?_, d, fun z hz => ?_⟩
  · change G.φ z ∈ B'.neg ↔ _
    rw [hGF, hB'.mem_neg_iff, hB.mem_neg_iff, hF.negAll_iff hB hB' hκ hδ, hfl]
  · change G.φ z ∈ B'.mark ↔ _
    rw [hGF, hF.mark_iff hB hB']
  · change G.φ z ∈ B'.pos ↔ _
    rw [hGF, hB'.mem_pos_iff, hB.mem_pos_iff, hF.posAll_iff hB hB' hκ hδ, hfl, htop]
  · funext z z'
    by_cases h : B.IsIface z z'
    · obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
      obtain ⟨j, rfl⟩ := S.p.surjective c
      ext w
      have m1 := S.angle (k2 j) (fun q => by rw [← hG, hGF, hfl]) A A' h w
      rw [← hG, ← hG, ← D_piece G (φ₀ j) (hG j), ← D_piece G (φ₀ j) (hG j)] at m1
      exact m1
    · rw [hB.angle_empty z z' h, (hB'.pull G hκ hδ).angle_empty z z' (by rwa [hif])]
  · exact (congrArg B'.u (hGF z)).trans (hF.values hB hB' hκ hδ hz).1
  · exact (congrArg B'.a (hGF z)).trans (hF.values hB hB' hκ hδ hz).2

end VisSeq

section Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}
  {ι : Type} {𝒰 : Ultrafilter ι} {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0}


variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {N' : ℕ}
  {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {β' : ℝ → ℝ} {𝔅' : BuildingDisks B'} {L' : BaseLoops B' N'}
  {k₀' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {hk₀' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k₀' c)}
  {kk' : ι → ∀ c, AlmostComplexStructure E2 (Y' c).S} {hkk' : ∀ n c, (𝔅'.𝒟 c).AgreesOn (kk' n c)} {x' : ι → (GSp δ hB' N') 0} {x₀' : (GSp δ hB' N') 0}


/-- The case that the isomorphisms permute the pieces and the free special points in the same way for all `n`. -/
theorem GlueSeq.exists_iso_of_visible_lift_const [T2Space Q] [CompactSpace Q] (hβ : Neck.IsCutoff β) (hβ' : Neck.IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ)
    (hn : ∀ n, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ) (hn' : ∀ n, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ) {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop)
    (f : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)))
    (agree : ∀ n, AgreesAlong (f n) (glueBuilding β 𝔅 L (hkk n) (x n)) (glueBuilding β' 𝔅' L' (hkk' n) (x' n)) (hiddenPart 𝔅 (hkk n) (x n) (ℓ n)))
    (e : I ≃ I') (he : ∀ n c y, ((f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = e c)
    (σ : B.free → B'.free) (hσ : ∀ n p, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (σ p).1)
    (hinv : (glueBuilding β' 𝔅' L' hk₀' x₀').partInv univ = (glueBuilding β 𝔅 L hk₀ x₀).partInv univ) (hneg : (glueBuilding β' 𝔅' L' hk₀' x₀').neg.ncard = (glueBuilding β 𝔅 L hk₀ x₀).neg.ncard) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀'), (glueBuilding β 𝔅 L hk₀ x₀).Rel ((glueBuilding β' 𝔅' L' hk₀' x₀').pull F) ∧
      ∀ c' t' ξ' p' q', IsLift 𝒰 (𝔅'.𝒟 c') (gluePar x₀' c') (fun n => gluePar (x' n) c') t' ξ' p' q' → ξ' ∉ General.nodalPts ((𝔅'.𝒟 c').glueC (gluePar x₀' c') (k₀' c') (hk₀' c')) → (⟨c', ξ'⟩ : (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀').S) ∉ (glueBuilding β' 𝔅' L' hk₀' x₀').punct →
        ∃ c t ξ p q, (∀ n, (f n).φ ⟨c, t n⟩ = ⟨c', t' n⟩) ∧ F.φ ⟨c, ξ⟩ = ⟨c', ξ'⟩ ∧ IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q := by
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
  obtain ⟨T, rfl⟩ := exists_visSeq_f Λ Λ' h₀ h₀' le_rfl (δ.δ 0).pos hn (fun n => (hn' n).isShape) f (fun n => hiddenPart 𝔅 (hkk n) (x n) (ℓ n)) agree (fun c t ξ hξ ht => by
    obtain ⟨p, q, hl⟩ := exists_isLift (S.tendsto.gluePar S.mem₀ S.mem c) (Φ c) (a1 c) (a4 c) (a5 c) ht
    exact S.seen hℓ hl hξ) e he τ hτ1 fun n c z hz => hτ2 c z hz n
  obtain ⟨F, h1, h2⟩ := T.exists_iso_lim (S.angleLim Φ a4 a5) (S'.angleLim Φ' a4' a5') hinv hneg
  refine ⟨F, h1, fun c' t' ξ' p' q' hl hn1 hn2 => ?_⟩
  obtain ⟨j, rfl⟩ := T.p'.surjective c'
  have hnear := (hl.near (Φ' _) (a1' _) (a4' _) (a5' _)).resolve_right fun h => hn1 h.1
  obtain ⟨ξ, h3, h4⟩ := h2 j t' ξ' hn1 hn2 hnear
  obtain ⟨p, q, h5⟩ := exists_isLift (S.tendsto.gluePar S.mem₀ S.mem (T.p j)) (Φ _) (a1 _) (a4 _) (a5 _) (Or.inl h4)
  exact ⟨T.p j, _, ξ, p, q, fun n => (T.f_inc n j _).trans (congrArg (inc _ _) ((T.φ n j).φ.apply_symm_apply _)), h3, h5⟩

/-- **Glued buildings which agree off the parts of depth `ℓ_n → ∞`**: if the limits have the same numbers, then they are isomorphic, and the isomorphism is the limit of the maps: points `y'_n → y'`, where `[y']` is neither a node nor a puncture, are the images of points `y_n` which converge to a point over `F⁻¹[y']`. -/
theorem GlueSeq.exists_iso_of_visible_lift [T2Space Q] [CompactSpace Q] (hβ : Neck.IsCutoff β) (hβ' : Neck.IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ) {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop)
    (f : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)))
    (h : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ ∧
      AgreesAlong (f n) (glueBuilding β 𝔅 L (hkk n) (x n)) (glueBuilding β' 𝔅' L' (hkk' n) (x' n)) (hiddenPart 𝔅 (hkk n) (x n) (ℓ n)))
    (hinv : (glueBuilding β' 𝔅' L' hk₀' x₀').partInv univ = (glueBuilding β 𝔅 L hk₀ x₀).partInv univ) (hneg : (glueBuilding β' 𝔅' L' hk₀' x₀').neg.ncard = (glueBuilding β 𝔅 L hk₀ x₀).neg.ncard) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀'), (glueBuilding β 𝔅 L hk₀ x₀).Rel ((glueBuilding β' 𝔅' L' hk₀' x₀').pull F) ∧
      ∀ c' t' ξ' p' q', IsLift 𝒰 (𝔅'.𝒟 c') (gluePar x₀' c') (fun n => gluePar (x' n) c') t' ξ' p' q' → ξ' ∉ General.nodalPts ((𝔅'.𝒟 c').glueC (gluePar x₀' c') (k₀' c') (hk₀' c')) → (⟨c', ξ'⟩ : (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀').S) ∉ (glueBuilding β' 𝔅' L' hk₀' x₀').punct →
        ∃ c t ξ p q, (∀ᶠ n in 𝒰, (f n).φ ⟨c, t n⟩ = ⟨c', t' n⟩) ∧ F.φ ⟨c, ξ⟩ = ⟨c', ξ'⟩ ∧ IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q := by
  classical
  have : Finite B.free := (hB.finite_special.subset subset_union_left).to_subtype
  have : Finite B'.free := (hB'.finite_special.subset subset_union_left).to_subtype
  have : Finite (B.free → B'.free) := Pi.finite
  have h1 : ∀ᶠ n in 𝒰, ∃ j : (I ≃ I') × (B.free → B'.free), (∀ c y, ((f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = j.1 c) ∧
      ∀ p, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (j.2 p).1 := by
    filter_upwards [h] with n ⟨b1, b2, hf⟩
    obtain ⟨e, g, hg⟩ := (f n).exists_pieces
    have h2 : ∀ p : B.free, ∃ p' : B'.free, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) p'.1 := fun p => by
      have h3 : MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1 ∈ (glueBuilding β 𝔅 L (hkk n) (x n)).free := mem_glue_free.2 ⟨_, p.2, rfl⟩
      have h4 : (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) ∈ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).free := (or_congr (or_congr (hf.neg _) (hf.mark _)) (hf.pos _)).2 h3
      obtain ⟨p', h5, h6⟩ := mem_glue_free.1 h4
      exact ⟨⟨p', h5⟩, h6.symm⟩
    choose σ hσ using h2
    exact ⟨(e, σ), fun c y => congrArg Sigma.fst (hg c y), hσ⟩
  obtain ⟨⟨e, σ⟩, h2⟩ := Ultrafilter.eventually_exists_iff.1 h1
  have hG := h2.and h
  obtain ⟨n₀, hn₀⟩ := hG.exists
  set G : ι → Prop := fun n => ((∀ c y, ((f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = e c) ∧
      ∀ p, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (σ p).1) ∧
    (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ ∧
      AgreesAlong (f n) (glueBuilding β 𝔅 L (hkk n) (x n)) (glueBuilding β' 𝔅' L' (hkk' n) (x' n)) (hiddenPart 𝔅 (hkk n) (x n) (ℓ n)) with hGdef
  set r : ι → ι := fun n => if G n then n else n₀ with hr
  have hrG : ∀ n, G (r n) := fun n => by
    by_cases h : G n
    · simp only [hr, if_pos h]; exact h
    · simp only [hr, if_neg h]; exact hn₀
  have hrn : ∀ᶠ n in 𝒰, r n = n := hG.mono fun n h => if_pos h
  obtain ⟨F, h3, h5⟩ := (S.reindex hrn).exists_iso_of_visible_lift_const hβ hβ' (S'.reindex hrn) h₀ h₀' (fun n => (hrG n).2.1) (fun n => (hrG n).2.2.1) (ℓ := fun n => ℓ (r n)) (hℓ.congr' (hrn.mono fun n h => (congrArg ℓ h).symm))
    (fun n => f (r n)) (fun n => (hrG n).2.2.2) e (fun n => (hrG n).1.1) σ (fun n => (hrG n).1.2) hinv hneg
  refine ⟨F, h3, fun c' t' ξ' p' q' hl hn1 hn2 => ?_⟩
  obtain ⟨c, t, ξ, p, q, h6, h7, h8⟩ := h5 c' _ ξ' p' _ (hl.reindex hrn) hn1 hn2
  refine ⟨c, fun n => (𝔅.𝒟 c).proj (gluePar (x n) c) (q n), ξ, p, q, ?_, h7, h8.dom, h8.proj, h8.lim, ?_, Eventually.of_forall fun _ => rfl, fun y hy => ⟨(h8.node y hy).1, ?_⟩⟩
  · filter_upwards [hrn, h8.eq] with n a b
    have h9 : ∀ m, m = n → (f m).φ ⟨c, (𝔅.𝒟 c).proj (gluePar (x m) c) (q n)⟩ = ⟨c', t' m⟩ → (f n).φ ⟨c, (𝔅.𝒟 c).proj (gluePar (x n) c) (q n)⟩ = ⟨c', t' n⟩ := by
      rintro m rfl h; exact h
    exact h9 _ a ((congrArg (fun s => (f (r n)).φ ⟨c, s⟩) b.symm).trans (h6 n))
  · filter_upwards [hrn, h8.mem] with n a b
    rwa [a] at b
  · exact (h8.node y hy).2.congr' (hrn.mono fun n h => by simp only [h])

end Glue

end SFT
