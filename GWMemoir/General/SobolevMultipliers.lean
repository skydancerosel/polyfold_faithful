import GWMemoir.General.GluedLocalClasses

/-!
# Products of functions of class `H^m` and `H^k`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 5.7 (p. 164), for the
local classes on a surface and for the classes in polar coordinates at the nodal points: for
`m ≥ 3`, `2 ≤ k ≤ m` a function of class `(m, ρ)` with an asymptotic constant multiplies the class
`(k, δ)`, for all weights `ρ, δ ≥ 0`.  This is used for the bundle maps `Γ` of §3.6 (p. 93), which are
of class `(3 + n, δ_n)` only.

## Main results

* **`sobInvAt_bilin`**, `sobInvHloc_clm_apply`: the local product.
* `cylH_mul`, **`EndClass.bilin`**: the product at the end of a half-cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

section Local

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {L : (ℝ × ℝ) ≃L[ℝ] V} {k m : ℕ} {w : V}

/-- **The product of two functions of the classes `m ≥ 3` and `k`, `2 ≤ k ≤ m`.** -/
theorem sobInvAt_mul_of_le (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) {f g : V → ℝ}
    (hf : SobInvAt L m f w) (hg : SobInvAt L k g w) : SobInvAt L k (fun v => f v * g v) w := by
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((hf.2.and hg.2).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  refine saG_sobInvAt_of_cut (hf.1.mul hg.1) (ε := ε * (1 / 16)) (by positivity) fun ℓ => ?_
  obtain ⟨a, ha⟩ := h1 (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨b, hb⟩ := h2 (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨c, hc, -⟩ := SobAlg.exists_mul hm hk hkm le_rfl le_rfl a b
  have hP : SobInvGood k fun p =>
      sobInv_χ p ^ 2 * (f (sobInv_pl L w ε p) * g (sobInv_pl L w ε p)) := by
    refine (saG_good_of_H _ c).congr_ae ?_
    filter_upwards [ha, hb, hc] with p h1 h2 h3
    rw [h3, h1, h2]
    simp only [sobInv_cut, ContinuousLinearMap.id_apply]
    ring
  have hcen : sobInv_pl L w ε (0, 1 / 2) = w := by simp [sobInv_pl]
  have h := saG_good_recut (k := k) hP (p₁ := (0, 1 / 2)) (ρ := 1 / 16) (by norm_num)
    (b := fun p => sobInv_χ p ^ 2)
    (G := fun p => f (sobInv_pl L w (ε * (1 / 16)) p) * g (sobInv_pl L w (ε * (1 / 16)) p))
    (sobInv_contDiff_χ.pow 2)
    (fun p _ => by simp only [saG_pl_theta, hcen])
    (fun p hp => pow_ne_zero 2 (saG_chi_pos (saG_theta_small (by norm_num) hp)).ne')
    (fun p hp => saG_mem_strip (saG_theta_small (by norm_num) hp).le)
  refine (h.const_mul (ℓ 1)).congr_ae (Eventually.of_forall fun p => ?_)
  have hℓ : ∀ r : ℝ, ℓ r = ℓ 1 * r := fun r => by
    rw [mul_comm, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
  simp only [sobInv_cut]
  rw [hℓ (f _ * g _)]
  ring

/-- **The product `B(f, g)` of maps of the classes `m` and `k`**, `B` bilinear. -/
theorem sobInvAt_bilin (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (B : E →L[ℝ] F →L[ℝ] G)
    {f : V → E} {g : V → F} (hf : SobInvAt L m f w) (hg : SobInvAt L k g w) :
    SobInvAt L k (fun v => B (f v) (g v)) w := by
  have h := p1wi_sum (L := L) (k := k) (w := w) Finset.univ fun i _ =>
    p1wi_sum (L := L) (k := k) (w := w) Finset.univ fun j _ =>
      gwIsoCmpA_sobInvAt_vec (sobInvAt_mul_of_le hm hk hkm (p1wi_coord hf i) (p1wi_coord hg j))
        (B (Module.finBasis ℝ E i) (Module.finBasis ℝ F j))
  refine h.congr (Eventually.of_forall fun v => ?_)
  have e : B (f v) (g v) = B (∑ i, p1wiCo E i (f v) • Module.finBasis ℝ E i)
      (∑ j, p1wiCo F j (g v) • Module.finBasis ℝ F j) := by rw [p1wiCo_sum, p1wiCo_sum]
  refine Eq.trans ?_ e.symm
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- **Families of linear maps of class `H^m_loc` act on the class `H^k_loc`.** -/
theorem sobInvHloc_clm_apply {n : ℕ} {X : NodalSurface n} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m)
    [FiniteDimensional ℝ G] {M : X.S → F →L[ℝ] G} {f : X.S → F} {y : X.S}
    (hM : SobInvHloc m M y) (hf : SobInvHloc k f y) : SobInvHloc k (fun z => M z (f z)) y :=
  sobInvAt_bilin hm hk hkm (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hM hf

end Local

section End

variable {k m : ℕ} {ρ δ : ℝ}

/-- The product `H^{m,ρ} · H^{k,δ} ⊂ H^{k,δ}`. -/
lemma cylH_mul (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) {f g : ℝ × ℝ → ℝ} (hf : P1WiH m ρ f)
    (hg : P1WiH k δ g) : P1WiH k δ fun p => f p * g p := by
  obtain ⟨hρ, a, ha⟩ := hf
  obtain ⟨hδ, b, hb⟩ := hg
  obtain ⟨c, hc, -⟩ := SobAlg.exists_mul hm hk hkm hρ hδ a b
  have h : P1WiH k (ρ + δ) fun p => f p * g p :=
    ⟨add_nonneg hρ hδ, c, hc.trans (by filter_upwards [ha, hb] with p h1 h2; rw [h1, h2])⟩
  exact cylH_weight hδ (le_add_of_nonneg_left hρ) h

variable {V W G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A function of class `(m, ρ)` with an asymptotic constant acts on the class `(k, δ)`.** -/
theorem EndClass.bilin (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) {F : ℝ × ℝ → V} {F₀ : V}
    (hF : EndClass m ρ F F₀) {g : ℝ × ℝ → W} (hg : P1WiEnd k δ g) (B : V →L[ℝ] W →L[ℝ] G) :
    P1WiEnd k δ fun p => B (F p) (g p) := by
  have hδ := hg.nonneg
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  obtain ⟨s₁, h4, h5, h6⟩ := hg
  have hF1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p := fun p hp => by
    have := (h1 p hp).add (continuousAt_const (y := F₀))
    exact this.congr (Eventually.of_forall fun q => sub_add_cancel _ _)
  have hF2 : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t) := fun s t hs => by
    have := h2 s t hs
    simpa using this
  set a := max (s₀ + 1) s₁ with ha
  have ha0 : s₀ + 1 ≤ a := le_max_left _ _
  have ha1 : s₁ ≤ a := le_max_right _ _
  refine ⟨a, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · exact (B.continuous.continuousAt.comp (hF1 p (by linarith))).clm_apply (h4 p (by linarith))
  · simp only [hF2 s t (by linarith), h5 s t (by linarith)]
  · have k1 := P1WiH.sum (k := k) Finset.univ hδ fun i _ => P1WiH.sum (k := k) Finset.univ hδ
      fun j _ => (cylH_mul hm hk hkm (h3 s₀ le_rfl (p1wiCo V i))
        (h6 s (by linarith) (p1wiCo W j))).smul
        (ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)))
    have k2 := h6 s (by linarith) (ℓ.comp (B F₀))
    refine (k1.add k2).congr' fun p => ?_
    have e1 : ∀ (x : V) (y : W), ∑ i, ∑ j, ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)) *
        (p1wiCo V i x * p1wiCo W j y) = ℓ (B x y) := fun x y => by
      conv_rhs => rw [← p1wiCo_sum x, ← p1wiCo_sum y]
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)) *
        ((Real.smoothTransition (p.1 - s₀) * p1wiCo V i (F p - F₀)) *
          (Real.smoothTransition (p.1 - s) * p1wiCo W j (g p))) =
        Real.smoothTransition (p.1 - s) *
          (Real.smoothTransition (p.1 - s₀) * ℓ (B (F p - F₀) (g p))) := by
      rw [← e1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, p1wi_beta_mul (by linarith), ← mul_add, map_sub, sub_apply, map_sub]
    congr 1
    change _ - _ + ℓ (B F₀ (g p)) = _
    ring

/-- **Families of linear maps of class `(m, ρ)` act on the class `(k, δ)`.** -/
theorem EndClass.clm_apply_end (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) [FiniteDimensional ℝ G]
    {M : ℝ × ℝ → W →L[ℝ] G} {M₀ : W →L[ℝ] G} (hM : EndClass m ρ M M₀) {g : ℝ × ℝ → W}
    (hg : P1WiEnd k δ g) : P1WiEnd k δ fun p => M p (g p) :=
  hM.bilin hm hk hkm hg (ContinuousLinearMap.id ℝ (W →L[ℝ] G))

end End

end GWMemoir.General
