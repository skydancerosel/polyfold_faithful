import SFT.Examples.MappingTorusKernel
import SFT.Examples.StripMax

/-!
# The mapping torus: holomorphic cylinders have area zero

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 3.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.5.

Let `Q` be the mapping torus of a hyperbolic matrix and `(a, w) : ℝ × ℝ/ℤ → ℝ × Q` a holomorphic map with `∂_s w → 0` for `s → ±∞`. The forms `e^{-μt} dU` and `e^{μt} dS` are forms on `Q`, and `ω` is their product.

1. `∂_s a - i ∂_t a` is holomorphic and bounded, so it is constant, `= k`. In a local lift of `w` the coordinate `t` is `k τ + c`.
2. `P = e^{-μt} dU(∂_s w)` and `R = e^{μt} dS(∂_s w)` satisfy `P_s = R_τ - μk R`, `R_s = -P_τ - μk P` and tend to `0` for `s → ±∞`. So `P = R = 0`, by the maximum principle.
3. `w^*ω(∂_s, ∂_τ) = P² + R²`.

* `exists_stripLift`: local lifts of `w` to `ℝ³`; `EigenBasis.stripLift_eq`: the equations of a holomorphic map.
* **`EigenBasis.strip_om_eq_zero`**: `w^*ω = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open MulAction QuotientMfd E3 StripMax

variable {A : SL(2, ℤ)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ε : MappingTorus A → V} {w : ℝ × ℝ → MappingTorus A} {a : ℝ × ℝ → ℝ}

/-- The derivatives have the period `1`. -/
theorem StripMax.Per.fderiv {f : ℝ × ℝ → V} (h : Per f) (v : ℝ × ℝ) : Per fun p => fderiv ℝ f p v := fun s t => by
  have h1 : (fun p : ℝ × ℝ => f (p + (0, 1))) = f := funext fun p => by
    have := h p.1 p.2
    rwa [show p + (0, 1) = (p.1, p.2 + 1) from Prod.ext (add_zero _) rfl]
  have h2 := congrArg (fun g => _root_.fderiv ℝ g (s, t) v) h1
  simp only [fderiv_comp_add_right] at h2
  rwa [show ((s, t) : ℝ × ℝ) + (0, 1) = (s, t + 1) from Prod.ext (add_zero _) rfl] at h2

/-- The derivative of a map to the mapping torus. -/
def stripD (w : ℝ × ℝ → MappingTorus A) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) w p

/-- **Local lifts** of a smooth map to the mapping torus. -/
theorem exists_stripLift (hε : IsProperEmbedding E3 ε) (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ w) (p₀ : ℝ × ℝ) : ∃ F : ℝ × ℝ → E3, ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ F p ∧ proj (DeckGroup A) (F p) = w p ∧
    ∃ g : DeckGroup A, lift (proj (DeckGroup A) (F p)) = g • F p ∧ ∀ v, stripD w p v = fderiv ℝ (fun x : E3 => g • x) (F p) (fderiv ℝ F p v) := by
  obtain ⟨z₀, hz₀⟩ := surjective_proj (Γ := DeckGroup A) (w p₀)
  obtain ⟨ρ, r1, r2, r3⟩ := exists_localLift hε z₀
  rw [hz₀] at r1 r3
  have hcw : ContinuousAt w p₀ := hw.continuous.continuousAt
  have hs : ContDiff ℝ ∞ fun p => ε (w p) := (hε.contMDiff.comp hw).contDiff
  refine ⟨fun p => ρ (ε (w p)), ?_⟩
  filter_upwards [hs.continuous.continuousAt.eventually r1, (hcw.eventually r3).eventually_nhds] with p b1 b2
  have b3 : ContDiffAt ℝ ∞ (fun p => ρ (ε (w p))) p := b1.comp p hs.contDiffAt
  obtain ⟨g, g1, g2⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) (ρ (ε (w p)))
  refine ⟨b3, b2.self_of_nhds, g, g1, fun v => ?_⟩
  have k1 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) p g2 (b3.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (b2.mono fun s h => h.symm)
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] E3 => L v) k1.mfderiv

namespace EigenBasis

variable (e : EigenBasis A)

/-- The equation `(b', ζ') = J̃(b, ζ)` in the coordinates of a local lift. -/
theorem jtilde_lift_eq {z ζ ζ' : E3} {b b' : ℝ} {g : DeckGroup A} (hg : lift (proj (DeckGroup A) z) = g • z)
    (h : ((b', fderiv ℝ (fun x : E3 => g • x) z ζ') : ℝ × E3) = e.mappingTorusJ.Jtilde (proj (DeckGroup A) z) (b, fderiv ℝ (fun x : E3 => g • x) z ζ)) :
    b' = -t ζ ∧ t ζ' = b ∧ e.U ζ' = -(Real.exp (2 * e.μ * t z) * e.S ζ) ∧ e.S ζ' = Real.exp (-(2 * e.μ * t z)) * e.U ζ := by
  rw [e.Jtilde_proj hg (b, ζ)] at h
  have h1 := congrArg (fun x : ℝ × E3 => x.1) h
  have h2 := injective_smul g z (congrArg (fun x : ℝ × E3 => x.2) h)
  rw [Ih_apply] at h1 h2
  have ht : t (bas 1 none) = 1 := by change coordL 1 none (bas 1 none) = 1; rw [coordL_bas]; simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2]
    change coordL 1 none (b • bas 1 none + e.JE z ζ) = _
    rw [map_add, map_smul]
    change b • t (bas 1 none) + t (e.JE z ζ) = _
    rw [ht, t_JE]; simp
  · rw [h2, map_add, map_smul, e.U_bas, U_JE]; simp
  · rw [h2, map_add, map_smul, e.S_bas, S_JE]; simp

/-- The equations of a holomorphic strip in the coordinates of a local lift. -/
theorem stripLift_eq {F : ℝ × ℝ → E3} {p : ℝ × ℝ} (hol : ((pt a p, stripD w p (0, 1)) : ℝ × E3) = e.mappingTorusJ.Jtilde (w p) (ps a p, stripD w p (1, 0)))
    (hF : proj (DeckGroup A) (F p) = w p) (hg : ∃ g : DeckGroup A, lift (proj (DeckGroup A) (F p)) = g • F p ∧ ∀ v, stripD w p v = fderiv ℝ (fun x : E3 => g • x) (F p) (fderiv ℝ F p v)) :
    pt a p = -t (fderiv ℝ F p (1, 0)) ∧ t (fderiv ℝ F p (0, 1)) = ps a p ∧ e.U (fderiv ℝ F p (0, 1)) = -(Real.exp (2 * e.μ * t (F p)) * e.S (fderiv ℝ F p (1, 0))) ∧
      e.S (fderiv ℝ F p (0, 1)) = Real.exp (-(2 * e.μ * t (F p))) * e.U (fderiv ℝ F p (1, 0)) := by
  obtain ⟨g, g1, g2⟩ := hg
  rw [g2, g2, ← hF] at hol
  exact e.jtilde_lift_eq g1 hol

/-- Continuous functions of `(ε(w), ∂_s ε(w))` which vanish for `∂_s ε(w) = 0`. -/
theorem tendsto_of_ambient {F : V × (ℝ × V) → ℝ} (hF : Continuous F) (h0 : ∀ q, F (ε q, 0) = 0) (hε : Continuous ε) {x : ℝ × ℝ → V} {l : Filter (ℝ × ℝ)} (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun p => F (ε (w p), (0, x p))) l (𝓝 0) := by
  have hK : IsCompact (range ε) := isCompact_range hε
  have h1 : ∀ q : ℝ × V, q = 0 → ∀ η > 0, ∀ᶠ q' in 𝓝 q, ∀ y ∈ range ε, |F (y, q')| < η := by
    rintro q rfl η hη
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨q₀, rfl⟩ := hy
    have h2 : ContinuousAt (fun z : (ℝ × V) × V => |F (z.2, z.1)|) (0, ε q₀) := (hF.comp (continuous_snd.prodMk continuous_fst)).abs.continuousAt
    exact h2.eventually (gt_mem_nhds (by simpa [h0] using hη))
  rw [Metric.tendsto_nhds]
  intro η hη
  have h3 : Tendsto (fun p => ((0 : ℝ), x p)) l (𝓝 0) := by
    have := (tendsto_const_nhds (x := (0 : ℝ)) (f := l)).prodMk_nhds hx
    exact this
  filter_upwards [h3.eventually (h1 0 rfl η hη)] with p hp
  simpa using hp _ (mem_range_self (w p))

/-- **A holomorphic map `(a, w)` of the cylinder `ℝ × ℝ/ℤ` to `ℝ × Q`, for which `∂_s w → 0` at both ends, has `w^*ω = 0`.** -/
theorem strip_om_eq_zero (hε : IsProperEmbedding E3 ε) (ha : ContDiff ℝ ∞ a) (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ w) (qa : Per a) (qw : Per w)
    (hol : ∀ p, ((pt a p, stripD w p (0, 1)) : ℝ × E3) = e.mappingTorusJ.Jtilde (w p) (ps a p, stripD w p (1, 0)))
    (b1 : ∃ C, ∀ᶠ p in comap Prod.fst atTop, |ps a p| ≤ C) (b2 : ∃ C, ∀ᶠ p in comap Prod.fst atBot, |ps a p| ≤ C)
    (b3 : Tendsto (pt a) (comap Prod.fst atTop) (𝓝 0)) (b4 : ∃ C, ∀ᶠ p in comap Prod.fst atBot, |pt a p| ≤ C)
    (l1 : Tendsto (fun p => fderiv ℝ (fun p => ε (w p)) p (1, 0)) (comap Prod.fst atTop) (𝓝 0)) (l2 : Tendsto (fun p => fderiv ℝ (fun p => ε (w p)) p (1, 0)) (comap Prod.fst atBot) (𝓝 0)) (p : ℝ × ℝ) :
    stdOm 1 ![stripD w p (1, 0), stripD w p (0, 1)] = 0 := by
  have hpt : ∀ {f : ℝ × ℝ → ℝ}, Per f → ∀ v, Per fun p => fderiv ℝ f p v := fun h v => StripMax.Per.fderiv h v
  have hsm : ∀ {f : ℝ × ℝ → ℝ} {p}, ContDiffAt ℝ ∞ f p → ∀ v, ContDiffAt ℝ ∞ (fun p => fderiv ℝ f p v) p := fun h v => (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hs : ContDiff ℝ ∞ fun p => ε (w p) := (hε.contMDiff.comp hw).contDiff
  -- step 1: `∂_t a = 0` and `∂_s a` is constant
  have lin : ∀ {F : ℝ × ℝ → E3} {p}, ContDiffAt ℝ ∞ F p → ∀ (L : E3 →L[ℝ] ℝ) v, fderiv ℝ (fun p => L (F p)) p v = L (fderiv ℝ F p v) := fun {F p} h L v => by
    rw [show (fun p => L (F p)) = L ∘ F from rfl, fderiv_comp p L.differentiableAt (h.differentiableAt (by simp)), L.fderiv]; rfl
  have c1 : ∀ p, ps (ps a) p = pt (fun p => -pt a p) p := fun p => by
    obtain ⟨F, hF⟩ := exists_stripLift hε hw p
    have h1 : ps a =ᶠ[𝓝 p] pt fun p => tL (F p) := hF.mono fun q hq => ((e.stripLift_eq (hol q) hq.2.1 hq.2.2).2.1.symm.trans (lin hq.1 tL _).symm)
    have h2 : (fun p => -pt a p) =ᶠ[𝓝 p] ps fun p => tL (F p) := hF.mono fun q hq => by
      change -pt a q = _
      rw [(e.stripLift_eq (hol q) hq.2.1 hq.2.2).1, neg_neg]; exact (lin hq.1 tL _).symm
    rw [show ps (ps a) p = ps (pt fun p => tL (F p)) p from congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h1.fderiv_eq, show pt (fun p => -pt a p) p = pt (ps fun p => tL (F p)) p from congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h2.fderiv_eq]
    exact ps_pt (contDiffAt_infty.1 (tL.contDiff.contDiffAt.comp p hF.self_of_nhds.1) 2)
  have da : ∀ v, ContDiff ℝ ∞ fun p => fderiv ℝ a p v := fun v => contDiff_iff_contDiffAt.2 fun p => hsm ha.contDiffAt v
  have hneg : ∀ p v, fderiv ℝ (fun p => -pt a p) p v = -fderiv ℝ (pt a) p v := fun p v => by rw [fderiv_fun_neg]; rfl
  have b3' : ∃ C, ∀ᶠ p in comap Prod.fst atTop, |pt a p| ≤ C := ⟨1, (b3.eventually (Metric.closedBall_mem_nhds 0 one_pos)).mono fun p hp => by simpa using hp⟩
  have c2 := eq_const_of_cr (x := ps a) (y := fun p => -pt a p) ((da _).differentiable (by simp)) ((da _).neg.differentiable (by simp)) c1
    (fun p => by rw [show ps (fun p => -pt a p) p = _ from hneg p _, neg_neg]; exact (ps_pt (contDiffAt_infty.1 ha.contDiffAt 2)).symm)
    ((hpt qa _).bounded (da _).continuous b1 b2) (by simpa using (hpt qa _).bounded (da _).continuous b3' b4)
  have hne : NeBot (comap (Prod.fst : ℝ × ℝ → ℝ) atTop) := NeBot.comap_of_surj inferInstance Prod.fst_surjective
  have c3 : ∀ p, pt a p = 0 := fun p => tendsto_nhds_unique (tendsto_const_nhds.congr fun q => neg_injective (c2 p q).2) b3
  obtain ⟨k, hk⟩ : ∃ k, ∀ p, ps a p = k := ⟨ps a 0, fun p => (c2 p 0).1⟩
  -- step 2: the functions `P = e^{-μt} dU(∂_s)` and `R = e^{μt} dS(∂_s)`
  have amb : ∀ (σ : ℝ) (ℓ : E3 →L[ℝ] ℝ), (∀ (g : DeckGroup A) v, ℓ (mapL (A ^ g.k) v) = Real.exp (σ * g.k) * ℓ v) → ∃ G : ℝ × ℝ → ℝ, Per G ∧ Tendsto G (comap Prod.fst atTop) (𝓝 0) ∧ Tendsto G (comap Prod.fst atBot) (𝓝 0) ∧
      ∀ {F : ℝ × ℝ → E3} {p}, ContDiffAt ℝ ∞ F p → (∀ᶠ q in 𝓝 p, proj (DeckGroup A) (F q) = w q) → G p = Real.exp (-(σ * t (F p))) * ℓ (fderiv ℝ F p (1, 0)) := fun σ ℓ i1 => by
    obtain ⟨F, F1, F2⟩ := exists_liftFun hε (f := fun w => Real.exp (-(σ * t w.1)) * ℓ w.2.2) ((Real.contDiff_exp.comp (contDiff_const.mul (tL.comp pz).contDiff).neg).mul (ℓ.comp pζ).contDiff) fun g w => by
      rw [tanAct_apply, i1, show t (g • w.1) = t w.1 + g.k from rfl, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h0 : ∀ q, F (ε q, 0) = 0 := fun q => by
      obtain ⟨z, rfl⟩ := surjective_proj (Γ := DeckGroup A) q
      have := F2 (z, 0)
      rw [show liftP (liftE ε) (z, 0) = (ε (proj (DeckGroup A) z), 0) from Prod.ext rfl (Prod.ext rfl (map_zero _))] at this
      rw [this]; simp
    refine ⟨fun p => F (ε (w p), (0, fderiv ℝ (fun p => ε (w p)) p (1, 0))), fun s t => ?_, tendsto_of_ambient F1 h0 hε.contMDiff.continuous l1, tendsto_of_ambient F1 h0 hε.contMDiff.continuous l2, fun {F' p} h1 h2 => ?_⟩
    · have h3 : Per fun p => ε (w p) := fun s t => congrArg ε (qw s t)
      have h4 := StripMax.Per.fderiv h3 (1, 0) s t
      simp only at h4 ⊢
      rw [h4, qw]
    · have h3 : (fun p => ε (w p)) =ᶠ[𝓝 p] fun p => liftE ε (F' p) := h2.mono fun q hq => congrArg ε hq.symm
      have h4 : fderiv ℝ (fun p => ε (w p)) p (1, 0) = fderiv ℝ (liftE ε) (F' p) (fderiv ℝ F' p (1, 0)) := by
        rw [h3.fderiv_eq, show (fun p => liftE ε (F' p)) = liftE ε ∘ F' from rfl, fderiv_comp p ((contDiff_comp_proj hε.contMDiff).differentiable (by simp) _) (h1.differentiableAt (by simp))]; rfl
      change F (ε (w p), (0, fderiv ℝ (fun p => ε (w p)) p (1, 0))) = _
      rw [h4, show ε (w p) = liftE ε (F' p) from h3.self_of_nhds]
      exact F2 (F' p, (0, fderiv ℝ F' p (1, 0)))
  obtain ⟨P, P1, P2, P3, P4⟩ := amb e.μ e.U fun g v => by rw [e.U_map, mul_comm e.μ]
  obtain ⟨R, R1, R2, R3, R4⟩ := amb (-e.μ) e.S fun g v => by rw [e.S_map]; congr 2; ring
  -- step 3: the equations
  have loc : ∀ p, ∃ T U S : ℝ × ℝ → ℝ, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ T q ∧ ContDiffAt ℝ ∞ U q ∧ ContDiffAt ℝ ∞ S q ∧ ps T q = 0 ∧ pt T q = k ∧ P q = Real.exp (-(e.μ * T q)) * ps U q ∧ R q = Real.exp (e.μ * T q) * ps S q ∧
      pt U q = -(Real.exp (e.μ * T q) * R q) ∧ pt S q = Real.exp (-(e.μ * T q)) * P q ∧ stdOm 1 ![stripD w q (1, 0), stripD w q (0, 1)] = ps U q * pt S q - pt U q * ps S q := fun p => by
    obtain ⟨F, hF⟩ := exists_stripLift hε hw p
    refine ⟨fun p => tL (F p), fun p => e.U (F p), fun p => e.S (F p), ?_⟩
    filter_upwards [hF.eventually_nhds] with q hq
    obtain ⟨h1, h2, g, g1, g2⟩ := hq.self_of_nhds
    obtain ⟨k1, k2, k3, k4⟩ := e.stripLift_eq (hol q) h2 ⟨g, g1, g2⟩
    have hp := P4 h1 (hq.mono fun _ h => h.2.1)
    have hr := R4 h1 (hq.mono fun _ h => h.2.1)
    simp only [ps, StripMax.pt, lin h1]
    refine ⟨tL.contDiff.contDiffAt.comp q h1, e.U.contDiff.contDiffAt.comp q h1, e.S.contDiff.contDiffAt.comp q h1, ?_, k2.trans (hk q), hp, ?_, ?_, ?_, ?_⟩
    · have := c3 q; rw [k1] at this; exact neg_eq_zero.1 this
    · rw [hr]; congr 2; change -(-e.μ * t (F q)) = e.μ * t (F q); ring
    · rw [k3, hr, ← mul_assoc, ← Real.exp_add]; congr 3; change _ = e.μ * t (F q) + -(-e.μ * t (F q)); ring
    · rw [k4, hp, ← mul_assoc, ← Real.exp_add]; congr 2; change _ = -(e.μ * t (F q)) + -(e.μ * t (F q)); ring
    · rw [g2, g2, DeckGroup.fderiv_smul, stdOm_mapL, e.stdOm_eq_US]
  have smP : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨T, U, S, h⟩ := loc p
    exact ((Real.contDiff_exp.contDiffAt.comp p (contDiffAt_const.mul h.self_of_nhds.1).neg).mul (hsm h.self_of_nhds.2.1 _)).congr_of_eventuallyEq (h.mono fun q hq => hq.2.2.2.2.2.1)
  have smR : ContDiff ℝ ∞ R := contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨T, U, S, h⟩ := loc p
    exact ((Real.contDiff_exp.contDiffAt.comp p (contDiffAt_const.mul h.self_of_nhds.1)).mul (hsm h.self_of_nhds.2.2.1 _)).congr_of_eventuallyEq (h.mono fun q hq => hq.2.2.2.2.2.2.1)
  -- the derivative of `e^{σT} f`
  have dexp : ∀ {T f : ℝ × ℝ → ℝ} {p} (σ : ℝ) (v), DifferentiableAt ℝ T p → DifferentiableAt ℝ f p → fderiv ℝ (fun p => Real.exp (σ * T p) * f p) p v = Real.exp (σ * T p) * (fderiv ℝ f p v + σ * fderiv ℝ T p v * f p) := fun {T f p} σ v h1 h2 => by
    have h3 : HasFDerivAt (fun p => Real.exp (σ * T p) * f p) _ p := (h1.hasFDerivAt.const_mul σ).exp.mul h2.hasFDerivAt
    rw [h3.fderiv]; simp; ring
  have key : ∀ p, ps P p = pt R p - e.μ * k * R p ∧ ps R p = -pt P p - e.μ * k * P p := fun p => by
    obtain ⟨T, U, S, h⟩ := loc p
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, -⟩ := h.self_of_nhds
    have dT := t1.differentiableAt (by simp)
    have dP := smP.differentiable (by simp) p
    have dR := smR.differentiable (by simp) p
    have EP : P =ᶠ[𝓝 p] fun q => Real.exp (-e.μ * T q) * ps U q := h.mono fun q hq => by beta_reduce; rw [hq.2.2.2.2.2.1, neg_mul]
    have ER : R =ᶠ[𝓝 p] fun q => Real.exp (e.μ * T q) * ps S q := h.mono fun q hq => hq.2.2.2.2.2.2.1
    have EU : pt U =ᶠ[𝓝 p] fun q => -(Real.exp (e.μ * T q) * R q) := h.mono fun q hq => hq.2.2.2.2.2.2.2.1
    have ES : pt S =ᶠ[𝓝 p] fun q => Real.exp (-e.μ * T q) * P q := h.mono fun q hq => by beta_reduce; rw [hq.2.2.2.2.2.2.2.2.1, neg_mul]
    have dU := (hsm t2 (1, 0)).differentiableAt (by simp)
    have dS := (hsm t3 (1, 0)).differentiableAt (by simp)
    have x1 : ∀ v, fderiv ℝ P p v = _ := fun v => (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) EP.fderiv_eq).trans (dexp (-e.μ) v dT dU)
    have x2 : ∀ v, fderiv ℝ R p v = _ := fun v => (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) ER.fderiv_eq).trans (dexp e.μ v dT dS)
    have x3 : ps (pt U) p = -(Real.exp (e.μ * T p) * (ps R p + e.μ * ps T p * R p)) := by
      refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) EU.fderiv_eq).trans ?_
      rw [fderiv_fun_neg]; exact congrArg Neg.neg (dexp e.μ (1, 0) dT dR)
    have x4 : ps (pt S) p = Real.exp (-e.μ * T p) * (ps P p + -e.μ * ps T p * P p) := (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) ES.fderiv_eq).trans (dexp (-e.μ) (1, 0) dT dP)
    rw [ps_pt (contDiffAt_infty.1 t2 2), t4] at x3
    rw [ps_pt (contDiffAt_infty.1 t3 2), t4] at x4
    have y1 : pt P p = Real.exp (-e.μ * T p) * (pt (ps U) p + -e.μ * pt T p * ps U p) := x1 (0, 1)
    have y2 : pt R p = Real.exp (e.μ * T p) * (pt (ps S) p + e.μ * pt T p * ps S p) := x2 (0, 1)
    have hE : Real.exp (-e.μ * T p) * Real.exp (e.μ * T p) = 1 := by rw [← Real.exp_add]; simp
    rw [x3, t5] at y1
    rw [x4, t5] at y2
    have z1 := EP.self_of_nhds
    have z2 := ER.self_of_nhds
    simp only at z1 z2
    constructor
    · rw [y2, z2]; linear_combination (-(ps P p)) * hE
    · rw [y1, z1]; linear_combination (-(ps R p)) * hE
  have fin := eq_zero_of_system (contDiff_infty.1 smP 2) (contDiff_infty.1 smR 2) P1 R1 P2 P3 R2 R3 (fun p => (key p).1) (fun p => (key p).2) p
  obtain ⟨T, U, S, h⟩ := loc p
  obtain ⟨-, -, -, -, -, -, -, t8, t9, t10⟩ := h.self_of_nhds
  rw [t10, t8, t9, fin.1, fin.2]; ring

end EigenBasis
end SFT
