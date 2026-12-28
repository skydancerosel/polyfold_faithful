import SFT.Invariance.SphereDiscs
import SFT.Invariance.StepDataSols
import SFT.Invariance.SpherePieces
import SFT.Invariance.MarkedDataExists

/-!
# The data for a functor which does not depend on the map on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 15 and 18.

Let `r_q` replace the map on the marked sphere by the constant map `q`.

* `EarlierInv.sphere`: the data of the earlier blocks do not perturb on the marked sphere and do not depend on the map on it.
* `sols_viaSphere_iff_prodSols'`: the solutions of `Λ₀ ∘ r_q` with several floors are the products of solutions, if those of `Λ₀` are.
* `hasNeckRep_viaSphere`: the neck condition for `Λ₀ ∘ r_q` at the products of solutions, from the collar formula.
* **`viaSphereStep`**: the statement `ViaSphereStep`, from the behaviour of the multisections, of the collar formula and of the coherence of the discs under `r_q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization StrongBundle

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

attribute [local instance] markedDataKeys

variable {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} {q : Q} {V₀ : Set (BldSpace δ)} {Λ₀ : FormSpace δ → ℚ≥0} {d : DiscFam δ}

/-- The buildings of the key `(block, b)` are those of the class `b` with a marked sphere. -/
theorem mem_blockKey_iff {α : Building H 3 (δ.δ 0).δ} : Position.Mem .block b α ↔ α.IsMarked ∧ α.cls = b := and_congr_left' ⟨fun h => h rfl, fun h _ => h⟩

/-- **The data of the earlier blocks** do not perturb on the marked sphere and do not depend on the map on it. -/
theorem EarlierInv.sphere (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) (b' : BClass H) (hb : DataKeys.Lt δ ((Position.block, b') : Position × BClass H) (.block, b)) :
    (𝒟 (.block, b')).SphereVanish ∧ (𝒟 (.block, b')).SphereFree ∧ (𝒟 (.block, b')).U ⊆ (𝒟 (.block, b')).Up := by
  by_cases h0 : (markedDataKeys δ).IsEmpty ((Position.block, b') : Position × BClass H)
  · rw [hE.1 _ h0]
    exact ⟨ClassData.sphereVanish_empty, ⟨empty_subset _, fun _ _ _ => Iff.rfl, fun _ h => h.elim, Subset.rfl⟩, Subset.rfl⟩
  · have h1 := hE.2 _ h0 hb
    have h2 := hI b' h0 hb
    exact ⟨fun α hα => ((sphereClass_isOver_iff h1.isOpen_Up).1 h2.isOver).2 α hα (((DataKeys.mem_memSet _ _).1 (h1.sub_class hα)).1 rfl), h2.free, h1.sub⟩

/-- **The solutions of `Λ₀ ∘ r_q` with several floors are the products of solutions**, if those of `Λ₀` are. -/
theorem sols_viaSphere_iff_prodSols' (hc : ModuliCompact δ) (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) (hv : ClassData.SphereVanish ⟨V₀, V₀, Λ₀, d⟩)
    (hs : ∀ α : Building H 3 (δ.δ 0).δ, 1 ≤ α.data.top → ∀ s : ℝ, (buildingClass δ α, s) ∈ ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H))
    {d' : DiscFam δ} {α : Building H 3 (δ.δ 0).δ} (ht : 1 ≤ α.data.top) (s : ℝ) :
    (buildingClass δ α, s) ∈ ClassData.sols ⟨viaU q V₀, viaU q V₀, viaSphere q Λ₀, d'⟩ ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) := by
  by_cases h : α.IsMarked
  · rw [mem_prodSols_setSphere hc hE.1 (hI.sphere hE) h q, ← hs _ (show 1 ≤ (α.setSphere h q).data.top from ht)]
    exact mem_sols_viaSphere hv h
  · exact iff_of_false (fun h1 => h (mem_markedSet.1 h1.1.1)) fun h1 => h (mem_blockKey_iff.1 (mem_prodSols.1 h1).1).1

/-- **The neck condition** for a functor which satisfies the collar formula at a product of solutions. -/
theorem hasNeckRep_of_isCollar (hn : 2 ≤ n) (hc : ModuliCompact δ) (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) {Λ : FormSpace δ → ℚ≥0} {p : Building H 3 (δ.δ 0).δ} {t : ℝ}
    (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) (h : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ) : HasNeckRep R Λ (buildingClass δ p) := by
  obtain ⟨V₁, Λ₁, -, -, -, -, a5, -⟩ := exists_collar_all (stepStatements_marked hn R) hc hE
  obtain ⟨V, v1, v2, v3⟩ := collarUnique R hc 𝒟 _ hE p t hp Λ Λ₁ h (a5 p t hp).1
  exact (a5 p t hp).2.congr v1 v2 v3

set_option maxHeartbeats 1000000 in
/-- **The data for `Λ₀ ∘ r_q`.** The statement `ViaSphereStep` for the class `b`, if the data of the earlier keys are good and the earlier blocks satisfy `BlockInv`. The following properties of `r_q` are hypotheses:
* `h₁`, `h₂`: the replacement is continuous, and the preimage of an open set is open;
* `h₃`: if `Λ` is a multisection over `𝒰` which does not perturb on the marked sphere, then so is `Λ ∘ r_q` over the preimage of `𝒰`;
* `h₄`, `h₅`: at a product of solutions `p`, the collar formula of `Λ` and the coherence of the field of discs `d'` at `r_q(p)` give those of `Λ ∘ r_q` and `d' ∘ r_q` at `p`. -/
theorem viaSphereStep (hn : 2 ≤ n) (hc : ModuliCompact δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hb : ¬ (markedDataKeys δ).IsEmpty ((Position.block, b) : Position × BClass H))
    (hE : EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b)
    (h₁ : ContinuousOn (fun p : BldSpace δ × Q => setSphereClass p.1 p.2) (markedSet δ ×ˢ univ))
    (h₂ : ∀ {𝒰 : Set (BldSpace δ)}, IsOpen 𝒰 → ∀ q : Q, IsOpen (viaU q 𝒰))
    (h₃ : ∀ {𝒰 : Set (BldSpace δ)}, IsOpen 𝒰 → 𝒰 ⊆ markedSet δ → ∀ (q : Q) {Λ : FormSpace δ → ℚ≥0}, (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ) → (sphereClass R).IsOver (R.over (viaU q 𝒰)) (pullΛ R (viaSphere q Λ)))
    (h₄ : ∀ (p : Building H 3 (δ.δ 0).δ) (hp : p.IsMarked) (t : ℝ) (q : Q) (Λ : FormSpace δ → ℚ≥0), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) →
      IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) (p.setSphere hp q) Λ → IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p (viaSphere q Λ))
    (h₅ : ∀ (p : Building H 3 (δ.δ 0).δ) (hp : p.IsMarked) (t : ℝ) (q : Q) (V : Set (Building H 3 (δ.δ 0).δ)) (d' : DiscFam δ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → IsDiscField V d' → p.setSphere hp q ∈ V →
      IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) (p.setSphere hp q) d' → IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) p (discVia q d')) :
    ViaSphereStep R 𝒟 b := by
  intro q V₀ Λ₀ V d hV₀ hcl hov hcomp hs hol hcc hdV hdK hgp
  have I := stepStatements_marked (δ := δ) hn R
  have hF := (isTameFredholm_dbarJ hn δ R hR).1
  have hfree : (markedDataKeys δ).free ((Position.block, b) : Position × BClass H) := Or.inl rfl
  have hUm : V₀ ⊆ markedSet δ := fun z hz => by
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    exact mem_markedSet.2 (mem_blockKey_iff.1 (hcl α hz)).1
  have hv : ClassData.SphereVanish ⟨V₀, V₀, Λ₀, d⟩ := fun α hα => ((sphereClass_isOver_iff hV₀).1 hov).2 α hα (mem_markedSet.1 (hUm hα))
  have hUo := h₂ hV₀ q
  have hΛ := h₃ hV₀ hUm q hov
  have hΛ' := ((sphereClass_isOver_iff hUo).1 hΛ).1
  have hUa : viaU q V₀ ⊆ (markedDataKeys δ).memSet ((Position.block, b) : Position × BClass H) := fun z hz => by
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    have h : α.IsMarked := mem_markedSet.1 hz.1
    have h1 := mem_blockKey_iff.1 (hcl _ ((buildingClass_mem_viaU h).1 hz))
    exact (DataKeys.mem_memSet _ _).2 (mem_blockKey_iff.2 ⟨h, (cls_setSphere h q).symm.trans h1.2⟩)
  have hs' : ∀ α : Building H 3 (δ.δ 0).δ, 1 ≤ α.data.top → ∀ s : ℝ, (buildingClass δ α, s) ∈ ClassData.sols ⟨viaU q V₀, viaU q V₀, viaSphere q Λ₀, discVia q d⟩ ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) :=
    fun α ht s => sols_viaSphere_iff_prodSols' hc hE hI hv hs ht s
  -- the products of solutions
  have hprod : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → ∃ h : p.IsMarked, (buildingClass δ (p.setSphere h q), t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) := fun p t hp => by
    have h := (mem_blockKey_iff.1 (mem_prodSols.1 hp).1).1
    exact ⟨h, ((mem_prodSols_setSphere hc hE.1 (hI.sphere hE) h q).1 hp).2⟩
  have hcol : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p (viaSphere q Λ₀) ∧ HasNeckRep R (viaSphere q Λ₀) (buildingClass δ p) := fun p t hp => by
    obtain ⟨h, hp'⟩ := hprod p t hp
    have h1 := h₄ p h t q Λ₀ hp (hcc _ t hp').1
    exact ⟨h1, hasNeckRep_of_isCollar hn hc hE hp h1⟩
  have hsol : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ viaU q V₀ → ((markedDataKeys δ).free ((Position.block, b) : Position × BClass H) → 1 ≤ α.data.top) → ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ e : α.Forms, 0 < viaSphere q Λ₀ (formClass α e) ∧ α.cr = s • e) ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) := fun α hα ht s hs0 => by
    rw [← hs' α (ht hfree) s, ClassData.mem_sols]
    exact ⟨fun h => ⟨hα, hs0, h⟩, fun h => h.2.2⟩
  -- general position
  have hgp' : ∀ x, R.g x ∈ viaU q V₀ → 0 < pullΛ R (viaSphere q Λ₀) (R.F x) → IsInGeneralPositionAt R.F (pullΛ R (viaSphere q Λ₀)) x := fun x hx hpos => by
    by_cases h0 : floors δ (R.g x) = 0
    · exact hgp x hx h0 hpos
    · have hx1 := mem_levelSet_of_sol hF ((ebClass R).hasRepNear (hΛ'.2 x hx)) hpos
      exact ⟨hx1, onto_of_pos I hn hc hE hR hF.1.1.1 hUo hΛ' hcol hsol (R.S.A.X.PObj.levelMk 1 x hx1) hx (fun _ => Nat.one_le_iff_ne_zero.2 h0) hpos⟩
  -- the discs
  have hdf := hdV.via R q
  have hdK' : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' ClassData.sols ⟨viaU q V₀, viaU q V₀, viaSphere q Λ₀, discVia q d⟩ → ∃ h : α.IsMarked, α.setSphere h q ∈ V := by
    rintro α ⟨⟨z, t⟩, hz, rfl : z = _⟩
    have h : α.IsMarked := mem_markedSet.1 hz.1.1
    exact ⟨h, hdK _ ⟨_, ((mem_sols_viaSphere hv h).1 hz).2, rfl⟩⟩
  obtain ⟨D, h1, h2, h3, h4, h5⟩ := exists_stepData_sols (a := ((Position.block, b) : Position × BClass H)) (d := discVia q d) I hc hE hb hfree hUo hUa hΛ'
    (fun α hα hm => by
      obtain ⟨h, hbα⟩ := mem_blockKey_iff.1 hm
      exact (buildingClass_mem_viaU h).2 (hol _ (hα.setSphere h q) (mem_blockKey_iff.2 ⟨h.setSphere q, (cls_setSphere h q).trans hbα⟩)))
    hgp' (isCompact_sols_viaSphere h₁ hUm hv hcomp) hs' hcol ⟨_, hdf, hdK'⟩ fun p t hp => by
      obtain ⟨h, hp'⟩ := hprod p t hp
      have h6 : 1 ≤ (p.setSphere h q).data.top := (mem_prodSols.1 hp').2.1 hfree
      exact h₅ p h t q V d hp hdV (hdK _ ⟨_, (hs _ h6 t).2 hp', rfl⟩) (hcc _ t hp').2
  refine ⟨D, h1, h2, h3, h4, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨_, h4 ▸ hdf, fun α hα _ => hdK' α (h5 ▸ hα), ?_⟩, ?_⟩
  · rw [h5, h2, h3, h4]
  · rw [h2]; exact viaU_subset q _
  · rw [h2]; exact fun z hz q' => mem_viaU_iff hz q'
  · rw [h3]; exact fun z _ q' => congrFun (viaSphere_viaSphere q q' _) z
  · rw [h5, h2, h3, h4]
  · rintro α ⟨h, hα⟩ h' q'
    refine ⟨⟨h'.setSphere q', ?_⟩, fun ζ _ => ?_⟩
    · rw [setSphere_setSphere h']; exact hα
    · rw [h4, discVia_setSphere q q' d h']
  · rw [h2, h3]; exact hΛ

end SFT
