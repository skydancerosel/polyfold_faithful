import SFT.Building.PiecesNearIface

/-!
# Convergence on bounded parts at an interface, and orbit cylinders as an example

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (gluing with `β`); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147,
Lectures 7, 8 (the maps `(r, c^x, c^y, m, ϑ, h)` at an interface).

* **`locTendsto_iface`**: if the coordinates `(r_i, P_i, h_i)` at an interface converge, `r_i → 0`, then the maps converge in `H³` on bounded parts of the two half-cylinders.
* `phase_match`: at an interface with `r = 0` the phases at the two ends differ by `k ϑ`.
* **`neck_hypotheses`**: holomorphic maps with converging coordinates at an interface satisfy all hypotheses of `exists_neck_of_holomorphic`; **`end_hypotheses`**: the same for `exists_end_of_holomorphic`.
* **`exists_orbit_neck`**: orbit cylinders, for every sequence `r_i → 0`, `r_i ≥ 0`, and all converging constants, are an example. So the hypotheses of these theorems can be satisfied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {N : ℕ} {ι : Type*} {l : Filter ι}

/-! ## 1. Bounded parts -/

/-- Convergence on bounded parts relative to converging constants is convergence relative to the limits of the constants. -/
theorem HalfEv.fix_constants {γ₀ : S1 → RN N} (hγs : ContDiff ℝ ∞ (loopR γ₀)) {τ : ℝ} {κ : ℤ} (hκ : κ ≠ 0) {δ₀ : ℝ} {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N}
    (hX : HalfEv δ₀ ev l) {w : ι → ℝ × ℝ → Tgt N} {c₀ m₀ : ℝ} {h₀ : X} {c m : ι → ℝ} (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀))
    (hw : LocTendsto ev l (fun i p => w i p - stdEnd (loopR γ₀) τ κ (c i) (m i) p) h₀) : LocTendsto ev l (fun i p => w i p - stdEnd (loopR γ₀) τ κ c₀ m₀ p) h₀ := by
  have hs : ∀ i, ContDiff ℝ ∞ fun p => stdEnd (loopR γ₀) τ κ c₀ m₀ p - stdEnd (loopR γ₀) τ κ (c i) (m i) p := fun i => (contDiff_stdEnd hγs _ _ _ _).sub (contDiff_stdEnd hγs _ _ _ _)
  have h1 := hX.add_small hw (f' := fun i p => -(stdEnd (loopR γ₀) τ κ c₀ m₀ p - stdEnd (loopR γ₀) τ κ (c i) (m i) p)) (fun i => (hs i).neg)
    (fun i s t => by rw [stdEnd_per_one (loopR_per _), stdEnd_per_one (loopR_per _)]) fun ε hε => by
      filter_upwards [eventually_stdEnd hγs (loopR_per _) τ hκ hc hm 3 hε] with i hi j hj p
      have e : (fun p => -(stdEnd (loopR γ₀) τ κ c₀ m₀ p - stdEnd (loopR γ₀) τ κ (c i) (m i) p)) = -fun p => stdEnd (loopR γ₀) τ κ c₀ m₀ p - stdEnd (loopR γ₀) τ κ (c i) (m i) p := rfl
      rw [e, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hi j hj p
  simpa only [neg_sub, sub_add_sub_cancel] using h1

/-- If `f_i = std + ev h_i` on every bounded part and `h_i → h₀`, then `f_i` converges on bounded parts. -/
lemma locTendsto_of_eq {γ : ℝ → RN N} {τ : ℝ} {κ : ℤ} {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N} {w : ι → ℝ × ℝ → Tgt N} {h : ι → X} {h₀ : X} {c m : ι → ℝ} (hh : Tendsto h l (𝓝 h₀))
    (hw : ∀ ℓ : ℝ, ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → w i p = stdEnd γ τ κ (c i) (m i) p + ev (h i) p) : LocTendsto ev l (fun i p => w i p - stdEnd γ τ κ (c i) (m i) p) h₀ :=
  fun ℓ => ⟨h, h₀, hh, by filter_upwards [hw ℓ] with i hi p hp hp'; rw [hi p hp hp', add_sub_cancel_left], fun _ _ _ => rfl⟩

/-- Near the two ends of an interface the map is the standard map plus the remainder. -/
theorem eventually_ends {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} {r : ι → ℝ} {P : ι → W4} {P₀ : W4} {h : ι → (WeightedOrbit.sc o) 0} {vx vy : ι → ℂ → Tgt N}
    (hr0 : ∀ᶠ i in l, 0 ≤ r i) (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀)) (hv : ∀ᶠ i in l, IsIfaceVal β o γ₀ (r i) (P i) (h i) (vx i) (vy i))
    (hc : ∀ᶠ i in l, 0 < r i → ∀ t, Tendsto (fun s : ℝ => vy i (expPolar (s, t))) (𝓝[>] 0) (𝓝 (vy i (expPolar (0, t))))) (ℓ : ℝ) : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ →
      vx i (expPolar p) = ifX o γ₀ (P i) (h i) p ∧ vy i (expPolar p) = ifY o γ₀ (P i) (h i) p := by
  filter_upwards [hr0, hv, hc, eventually_neck o hr hP (2 * |ℓ| + 4)] with i h0 h1 h2 h3 p hp hp'
  rcases h0.eq_or_lt with h4 | h4
  · exact h1.zero h4.symm p hp
  have hl := h3.2 h4
  have hℓ := le_abs_self ℓ
  set R := glLength (parGl o.T (r i, P i)) with hR
  set ϑ := glTwist (parGl o.T (r i, P i)) with hϑ
  have e0 : ∀ v w : Tgt N, (1 : ℝ) • v + (0 : ℝ) • w = v := fun v w => by rw [one_smul, zero_smul, add_zero]
  have key : ∀ q : ℝ × ℝ, 0 < q.1 → q.1 < R / 2 - 1 → vy i (expPolar q) = ifY o γ₀ (P i) (h i) q := fun q hq hq' => by
    have a1 := h1.rev h4 (R - q.1, ϑ - q.2) (by change 0 < R - q.1; linarith) (by change R - q.1 < R; linarith)
    rw [h1.neck h4 (R - q.1, ϑ - q.2) (by change 0 ≤ R - q.1; linarith) (by change R - q.1 < R; linarith)] at a1
    change β (R - q.1 - R / 2) • ifX o γ₀ (P i) (h i) (R - q.1, ϑ - q.2) + β (-(R - q.1 - R / 2)) • tShift (expProfile (r i)) (ifY o γ₀ (P i) (h i) (R - (R - q.1), ϑ - (ϑ - q.2))) =
      tShift (expProfile (r i)) (vy i (expPolar (R - (R - q.1), ϑ - (ϑ - q.2)))) at a1
    rw [hβ.zero_of_ge (show 1 ≤ R - q.1 - R / 2 by linarith), hβ.one_of_le (-(R - q.1 - R / 2)) (by linarith), add_comm, e0, sub_sub_cancel, sub_sub_cancel] at a1
    have a2 := congrArg Prod.fst a1
    have a3 := congrArg Prod.snd a1
    simp only [tShift, add_left_inj] at a2 a3
    exact Prod.ext a2.symm a3.symm
  refine ⟨?_, ?_⟩
  · rw [h1.neck h4 p hp (by change p.1 < R; linarith [abs_nonneg ℓ])]
    change β (p.1 - R / 2) • _ + β (-(p.1 - R / 2)) • _ = _
    rw [hβ.one_of_le (p.1 - R / 2) (by linarith), hβ.zero_of_ge (show 1 ≤ -(p.1 - R / 2) by linarith), e0]
  · rcases hp.eq_or_lt with h5 | h5
    · -- the circle `s = 0`
      obtain ⟨s, t⟩ := p
      simp only at h5
      subst h5
      have b1 : Tendsto (fun s : ℝ => ifY o γ₀ (P i) (h i) (s, t)) (𝓝[>] 0) (𝓝 (ifY o γ₀ (P i) (h i) (0, t))) := by
        have b2 : Continuous fun s : ℝ => valN (h i) (dnP (s, t)) := (continuous_valN (h i)).comp ((by unfold clampN; fun_prop : Continuous fun s : ℝ => clampN s).prodMk (by dsimp only; exact continuous_const))
        have b3 : Continuous fun s : ℝ => stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (P i).2.1 ((P i).2.2.1 + o.k * (P i).2.2.2) (s, t) := by
          unfold stdEnd; exact ((continuous_const.mul continuous_id).add continuous_const).prodMk (by dsimp only; exact continuous_const)
        exact ((b3.add b2).tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (h2 h4 t) (b1.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact (key (s, t) hs.1 (by change s < R / 2 - 1; linarith [hs.2, abs_nonneg ℓ])).symm
    · exact key p h5 (by linarith)

/-- **Convergence on bounded parts at an interface**, at the lower and at the upper end. -/
theorem locTendsto_iface {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ : ContDiff ℝ ∞ (loopR γ₀)) {r : ι → ℝ} {P : ι → W4} {P₀ : W4} {h : ι → (WeightedOrbit.sc o) 0}
    {h₀ : (WeightedOrbit.sc o) 0} {vx vy : ι → ℂ → Tgt N}
    (hr0 : ∀ᶠ i in l, 0 ≤ r i) (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀)) (hh : Tendsto h l (𝓝 h₀)) (hv : ∀ᶠ i in l, IsIfaceVal β o γ₀ (r i) (P i) (h i) (vx i) (vy i))
    (hc : ∀ᶠ i in l, 0 < r i → ∀ t, Tendsto (fun s : ℝ => vy i (expPolar (s, t))) (𝓝[>] 0) (𝓝 (vy i (expPolar (0, t))))) :
    LocTendsto (evP (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)) l (fun i p => vx i (expPolar p) - stdEnd (loopR γ₀) o.T o.k P₀.1 P₀.2.2.1 p) (fun c => (h₀ c).1) ∧
      LocTendsto (evN (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)) l
        (fun i p => vy i (expPolar p) - stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) P₀.2.1 (P₀.2.2.1 + o.k * P₀.2.2.2) p) (fun c => (h₀ c).2) := by
  have hk1 : (o.k : ℤ) ≠ 0 := by have := o.one_le_k; omega
  have e := eventually_ends hβ hr0 hr hP hv hc
  have p1 : Tendsto (fun i => (P i).1) l (𝓝 P₀.1) := (continuous_fst.tendsto _).comp hP
  have p2 : Tendsto (fun i => (P i).2.1) l (𝓝 P₀.2.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp hP
  have p3 : Tendsto (fun i => (P i).2.2.1) l (𝓝 P₀.2.2.1) := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hP
  have p4 : Tendsto (fun i => (P i).2.2.2) l (𝓝 P₀.2.2.2) := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hP
  constructor
  · refine HalfEv.fix_constants hγ hk1 (halfEv_pos N o.δ o.δ_pos.le o.δ_mono l) p1 p3 (locTendsto_of_eq (h := fun i c => (h i c).1) ?_ fun ℓ => ?_)
    · exact tendsto_pi_nhds.2 fun c => (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.1 hh) c)
    · filter_upwards [e ℓ] with i hi p hp hp' using (hi p hp hp').1
  · refine HalfEv.fix_constants hγ (neg_ne_zero.2 hk1) (halfEv_neg N o.δ o.δ_pos.le o.δ_mono l) p2 (p3.add (p4.const_mul _)) (locTendsto_of_eq (h := fun i c => (h i c).2) ?_ fun ℓ => ?_)
    · exact tendsto_pi_nhds.2 fun c => (continuous_snd.tendsto _).comp ((tendsto_pi_nhds.1 hh) c)
    · filter_upwards [e ℓ] with i hi p hp hp' using (hi p hp hp').2

/-! ## 2. The hypotheses of the convergence theorems -/

/-- If two trivial cylinders with the same period approach the same map, their phases agree up to an integer. -/
lemma phase_eq {γ₀ : S1 → RN N} (hinj : Injective γ₀) {τ : ℝ} {κ : ℤ} {c c' m m' : ℝ} {f : ℝ × ℝ → Tgt N} (h1 : Tendsto (fun s => f (s, 0) - stdEnd (loopR γ₀) τ κ c m (s, 0)) atTop (𝓝 0))
    (h2 : Tendsto (fun s => f (s, 0) - stdEnd (loopR γ₀) τ κ c' m' (s, 0)) atTop (𝓝 0)) : ∃ n : ℤ, m = m' + n := by
  have h3 := (continuous_snd.tendsto _).comp (h2.sub h1)
  have e : (Prod.snd ∘ fun s => f (s, 0) - stdEnd (loopR γ₀) τ κ c' m' (s, 0) - (f (s, 0) - stdEnd (loopR γ₀) τ κ c m (s, 0))) = fun _ => loopR γ₀ m - loopR γ₀ m' := funext fun s => by
    simp only [comp_apply, stdEnd, Prod.snd_sub, mul_zero, zero_add]; abel
  rw [e, sub_zero] at h3
  have h4 : loopR γ₀ m = loopR γ₀ m' := sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 (show ((m - m' : ℝ) : S1) = 0 by rw [AddCircle.coe_sub, hinj h4, sub_self])
  exact ⟨n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩

section Hol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **The hypotheses for ends.**  If maps on a half-cylinder have converging constants and remainders and are holomorphic for `s > ℓ₀`, they satisfy the hypotheses of `exists_end_of_holomorphic`. -/
theorem end_hypotheses {γ : EmbeddedLoop E Q} {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (b : Bool) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {w : ι → ℝ × ℝ → Tgt N}
    {c m : ι → ℝ} {c₀ m₀ : ℝ} {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀)) (hh : Tendsto h l (𝓝 h₀))
    (hw : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → w i p = stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (c i) (m i) p + evP (h i) p)
    {ℓ₀ : ℝ} {a : ι → ℝ × ℝ → ℝ} {u : ι → ℝ × ℝ → Q} (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (a i) (u i) ∧ ∀ p : ℝ × ℝ, ℓ₀ < p.1 → w i p = (a i p, Φ (u i p))) :
    LocTendsto (evP (N := N) (δ := δ) (h0 := h0) (hmono := hmono)) l (fun i p => w i p - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c₀ m₀ p) h₀ ∧
      ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S₀ : ℝ, ∀ᶠ i in l, NearCyl J P Φ γ.1 b B ρ (cylI (S₀ : WithBot ℝ) ⊤) (a i) (u i) ∧ ∀ p : ℝ × ℝ, S₀ < p.1 → w i p = (a i p, Φ (u i p)) := by
  have hloop : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.comp γ.2.smooth).contDiff
  refine ⟨HalfEv.fix_constants hloop (sgnK_ne b P) (halfEv_pos N δ h0 hmono l) hc hm (locTendsto_of_eq hh fun ℓ => hw.mono fun i hi p hp _ => hi p hp), ?_⟩
  obtain ⟨B, hB, h1⟩ := exists_nearAt_endP hloop (loopR_per _) (sgn b * P.T) (sgnK b P.k) hh
  refine ⟨B, hB, fun ρ hρ => ?_⟩
  obtain ⟨S₀, hS₀, h2⟩ := h1 ρ hρ
  refine ⟨max S₀ ℓ₀, ?_⟩
  filter_upwards [h2, hw, hol] with i h3 h4 h5
  refine ⟨NearCyl.of_nearAt (h5.1.mono fun s hs => (le_max_right S₀ ℓ₀).trans_lt (WithBot.coe_lt_coe.1 hs.1)) fun s hs => ?_, fun p hp => h5.2 p ((le_max_right _ _).trans_lt hp)⟩
  have hs' : max S₀ ℓ₀ < s := WithBot.coe_lt_coe.1 hs.1
  refine NearAt.congr (h3 _ _ (w i) h4 s ((le_max_left _ _).trans_lt hs')) fun t => ?_
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ((le_max_right S₀ ℓ₀).trans_lt hs'))] with q hq using (h5.2 q hq).symm

/-- **The hypotheses for necks.**  If maps at an interface have converging coordinates `(r_i, P_i, h_i)` and are holomorphic at depth `> ℓ₀` at both ends, they satisfy the hypotheses of
`exists_neck_of_holomorphic`, with the length `R_i` of the neck and the twist `ϑ_i` of `P_i`. -/
theorem neck_hypotheses {γ : EmbeddedLoop E Q} {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ) {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} (hoT : o.T = P.T) (hok : o.k = P.k)
    {r : ι → ℝ} {P' : ι → W4} {P₀ : W4} {h : ι → (WeightedOrbit.sc o) 0} {h₀ : (WeightedOrbit.sc o) 0} {vx vy : ι → ℂ → Tgt N} (hr0 : ∀ᶠ i in l, 0 ≤ r i) (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P' l (𝓝 P₀))
    (hh : Tendsto h l (𝓝 h₀)) (hv : ∀ᶠ i in l, IsIfaceVal β o (Φ ∘ γ.1) (r i) (P' i) (h i) (vx i) (vy i))
    (hc : ∀ᶠ i in l, 0 < r i → ∀ t, Tendsto (fun s : ℝ => vy i (expPolar (s, t))) (𝓝[>] 0) (𝓝 (vy i (expPolar (0, t)))))
    {ℓ₀ : ℝ} {a a' : ι → ℝ × ℝ → ℝ} {u u' : ι → ℝ × ℝ → Q}
    (hx : ∀ᶠ i in l, IsJCyl J (cylI (ℓ₀ : WithBot ℝ) (cylTop (0 < r i) ℓ₀ (glLength (parGl o.T (r i, P' i))))) (a i) (u i) ∧
      ∀ p : ℝ × ℝ, ℓ₀ < p.1 → (0 < r i → p.1 < glLength (parGl o.T (r i, P' i)) - ℓ₀) → vx i (expPolar p) = (a i p, Φ (u i p)))
    (hy : ∀ᶠ i in l, r i = 0 → IsJCyl J (Ioi ℓ₀) (a' i) (u' i) ∧ ∀ p : ℝ × ℝ, ℓ₀ < p.1 → vy i (expPolar p) = (a' i p, Φ (u' i p))) :
    (∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S₀ : ℝ,
      (∀ᶠ i in l, NearCyl J P Φ γ.1 true B ρ (cylI (S₀ : WithBot ℝ) (cylTop (0 < r i) S₀ (glLength (parGl o.T (r i, P' i))))) (a i) (u i) ∧
        ∀ p : ℝ × ℝ, S₀ < p.1 → (0 < r i → p.1 < glLength (parGl o.T (r i, P' i)) - S₀) → vx i (expPolar p) = (a i p, Φ (u i p))) ∧
      ∀ᶠ i in l, r i = 0 → NearCyl J P Φ γ.1 false B ρ (cylI (S₀ : WithBot ℝ) ⊤) (a' i) (u' i) ∧ ∀ p : ℝ × ℝ, S₀ < p.1 → vy i (expPolar p) = (a' i p, Φ (u' i p))) ∧
      Tendsto (fun i => (P' i).2.2.2) l (𝓝 P₀.2.2.2) ∧ (∀ ℓ, ∀ᶠ i in l, 0 < r i → ℓ < glLength (parGl o.T (r i, P' i))) ∧
      (∀ᶠ i in l, 0 < r i → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (parGl o.T (r i, P' i)) →
        vx i (expPolar p) = tShift (expProfile (r i)) (vy i (expPolar (glLength (parGl o.T (r i, P' i)) - p.1, (P' i).2.2.2 - p.2)))) ∧
      (∀ᶠ i in l, r i = 0 → ∀ cx cy m M : ℝ, (∀ t, Tendsto (fun s => vx i (expPolar (s, t)) - stdEnd (loopR (Φ ∘ γ.1)) o.T o.k cx m (s, t)) atTop (𝓝 0)) →
        (∀ t, Tendsto (fun s => vy i (expPolar (s, t)) - stdEnd (loopR (Φ ∘ γ.1)) (-o.T) (-(o.k : ℤ)) cy M (s, t)) atTop (𝓝 0)) → ∃ n : ℤ, M = m + o.k * (P' i).2.2.2 + n) ∧
      LocTendsto (evP (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)) l (fun i p => vx i (expPolar p) - stdEnd (loopR (Φ ∘ γ.1)) o.T o.k P₀.1 P₀.2.2.1 p) (fun c => (h₀ c).1) ∧
      LocTendsto (evN (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)) l
        (fun i p => vy i (expPolar p) - stdEnd (loopR (Φ ∘ γ.1)) (-o.T) (-(o.k : ℤ)) P₀.2.1 (P₀.2.2.1 + o.k * P₀.2.2.2) p) (fun c => (h₀ c).2) := by
  have hloop : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.comp γ.2.smooth).contDiff
  have hinj : Injective (Φ ∘ γ.1) := hemb.injective.comp γ.2.inj
  have et : sgn true * P.T = o.T := by rw [sgn_true, one_mul, hoT]
  have ek : sgnK true P.k = (o.k : ℤ) := by rw [hok]; rfl
  have et' : sgn false * P.T = -o.T := by rw [sgn_false, neg_one_mul, hoT]
  have ek' : sgnK false P.k = -(o.k : ℤ) := by rw [hok]; rfl
  refine ⟨?_, ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hP, fun ℓ => (eventually_neck o hr hP ℓ).mono fun i hi => hi.2, ?_, ?_, locTendsto_iface hβ hloop hr0 hr hP hh hv hc⟩
  · obtain ⟨B, hB, h1⟩ := exists_nearAt_iface hβ hloop hr hP hh
    refine ⟨B, hB, fun ρ hρ => ?_⟩
    obtain ⟨S₀, hS₀, h2⟩ := h1 ρ hρ
    have m1 := le_max_left S₀ ℓ₀
    have m2 := le_max_right S₀ ℓ₀
    refine ⟨max S₀ ℓ₀, ?_, ?_⟩
    · filter_upwards [h2, hv, hx, hr0] with i h3 h4 h5 h6
      refine ⟨NearCyl.of_nearAt (h5.1.mono fun s hs => ?_) fun s hs => ?_, fun p hp hp' => h5.2 p (m2.trans_lt hp) fun h => (hp' h).trans_le (by linarith)⟩
      · rw [mem_cylI_top] at hs ⊢
        exact ⟨m2.trans_lt hs.1, fun h => (hs.2 h).trans_le (by linarith)⟩
      · rw [mem_cylI_top] at hs
        rw [et, ek]
        refine NearAt.congr (h3 _ _ h4 s (m1.trans_lt hs.1) (fun h => (hs.2 h).trans_le (by linarith)) h6).1 fun t => ?_
        by_cases h7 : 0 < r i
        · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (m2.trans_lt hs.1)), continuous_fst.continuousAt.eventually (gt_mem_nhds ((hs.2 h7).trans_le (by linarith : _ ≤ glLength (parGl o.T (r i, P' i)) - ℓ₀)))]
            with q hq hq' using (h5.2 q hq fun _ => hq').symm
        · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (m2.trans_lt hs.1))] with q hq using (h5.2 q hq fun h => absurd h h7).symm
    · filter_upwards [h2, hv, hy, hr0] with i h3 h4 h5 h6 h7
      obtain ⟨h8, h9⟩ := h5 h7
      refine ⟨NearCyl.of_nearAt (h8.mono fun s hs => m2.trans_lt (WithBot.coe_lt_coe.1 hs.1)) fun s hs => ?_, fun p hp => h9 p (m2.trans_lt hp)⟩
      have hs' : max S₀ ℓ₀ < s := WithBot.coe_lt_coe.1 hs.1
      rw [et', ek']
      refine NearAt.congr (h3 _ _ h4 s (m1.trans_lt hs') (fun h => absurd h7 h.ne') h6).2 fun t => ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (m2.trans_lt hs'))] with q hq using (h9 q hq).symm
  · filter_upwards [hv, eventually_neck o hr hP 0] with i h1 h2 h3 p hp hp'
    rw [h1.rev h3 p hp hp']
    obtain ⟨n', hn'⟩ := glTwist_orbitGluing h3 h2.1 (P' i).2.2.2
    change glTwist (parGl o.T (r i, P' i)) = _ at hn'
    have e : expPolar (glLength (parGl o.T (r i, P' i)) - p.1, glTwist (parGl o.T (r i, P' i)) - p.2) = expPolar (glLength (parGl o.T (r i, P' i)) - p.1, (P' i).2.2.2 - p.2) := by
      rw [← expPolar_add_int _ ((P' i).2.2.2 - p.2) n', hn']; congr 2; ring
    rw [e]
  · filter_upwards [hv] with i h1 h2 cx cy m M hx hy
    have t1 : Tendsto (fun s : ℝ => evP (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h i c).1) (s, 0)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨S, -, hS⟩ := tail_evP (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h i c).1) (half_pos hε)
      filter_upwards [eventually_ge_atTop S] with s hs
      rw [dist_zero_right]; exact (hS (s, 0) hs).trans_lt (half_lt_self hε)
    have t2 : Tendsto (fun s : ℝ => evN (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h i c).2) (s, 0)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨S, -, hS⟩ := tail_evN (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h i c).2) (half_pos hε)
      filter_upwards [eventually_ge_atTop S] with s hs
      rw [dist_zero_right]; exact (hS (s, 0) hs).trans_lt (half_lt_self hε)
    obtain ⟨n₁, hn₁⟩ := phase_eq hinj (f := fun p => vx i (expPolar p)) (hx 0) (c' := (P' i).1) (m' := (P' i).2.2.1) (t1.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      rw [(h1.zero h2 (s, 0) hs).1]; exact (add_sub_cancel_left _ _).symm))
    obtain ⟨n₂, hn₂⟩ := phase_eq hinj (f := fun p => vy i (expPolar p)) (hy 0) (c' := (P' i).2.1) (m' := (P' i).2.2.1 + o.k * (P' i).2.2.2) (t2.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      rw [(h1.zero h2 (s, 0) hs).2]; exact (add_sub_cancel_left _ _).symm))
    exact ⟨n₂ - n₁, by rw [hn₁, hn₂]; push_cast; ring⟩

/-! ## 3. Orbit cylinders -/

/-- The orbit cylinder with the constant `c` and the phase `m`. -/
theorem isJCyl_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (b : Bool) (c m : ℝ) (I : Set ℝ) :
    IsJCyl J I (fun p => sgn b * P.T * p.1 + c) (fun p => γ.1 ((sgn b * P.k * p.2 + m : ℝ) : S1)) := by
  have h := (isJCyl_trivial (J := J) hP (loopRot_mem hγ (m : S1)) b c).mono (I' := I) fun x _ => ⟨WithBot.bot_lt_coe x, WithTop.coe_lt_top x⟩
  have e : (fun p : ℝ × ℝ => (loopRot γ (m : S1)).1 ((sgn b * P.k * p.2 : ℝ) : S1)) = fun p => γ.1 ((sgn b * P.k * p.2 + m : ℝ) : S1) := funext fun p => by rw [loopRot_apply, AddCircle.coe_add]
  rwa [e] at h

open Classical in
/-- The function on the disc with the values `f(p)` at `e^{-2π(s+it)}`. -/
def ofPolar (f : ℝ × ℝ → Tgt N) (ζ : ℂ) : Tgt N := if h : ∃ p, expPolar p = ζ then f h.choose else 0

lemma ofPolar_expPolar {f : ℝ × ℝ → Tgt N} (hf : ∀ s t, f (s, t + 1) = f (s, t)) (p : ℝ × ℝ) : ofPolar f (expPolar p) = f p := by
  have h : ∃ q, expPolar q = expPolar p := ⟨p, rfl⟩
  rw [ofPolar, dif_pos h]
  obtain ⟨h1, n, h2⟩ := expPolar_injOn h.choose_spec
  have h3 := (show Function.Periodic (fun t => f (p.1, t)) 1 from hf p.1).int_mul n p.2
  rw [mul_one] at h3
  rw [show h.choose = (p.1, p.2 + n) from Prod.ext h1 h2]; exact h3

/-- **Orbit cylinders at an interface.**  For every sequence `r_i ≥ 0`, `r_i → 0`, and all converging constants `P_i` there are maps with the coordinates `(r_i, P_i, 0)`: glued orbit cylinders for `r_i > 0`, two orbit
cylinders for `r_i = 0`.  They satisfy the assumptions of `neck_hypotheses` for every `ℓ₀`, and so all hypotheses of `exists_neck_of_holomorphic`. -/
theorem exists_orbit_neck (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N}
    (hoT : o.T = P.T) (hok : o.k = P.k) {r : ι → ℝ} {P' : ι → W4} {P₀ : W4} (hr : Tendsto r l (𝓝 0)) (hP' : Tendsto P' l (𝓝 P₀)) (ℓ₀ : ℝ) :
    ∃ (vx vy : ι → ℂ → Tgt N) (a a' : ι → ℝ × ℝ → ℝ) (u u' : ι → ℝ × ℝ → Q), (∀ᶠ i in l, IsIfaceVal β o (Φ ∘ γ.1) (r i) (P' i) 0 (vx i) (vy i)) ∧
      (∀ i t, Tendsto (fun s : ℝ => vy i (expPolar (s, t))) (𝓝[>] 0) (𝓝 (vy i (expPolar (0, t))))) ∧
      (∀ i, IsJCyl J (cylI (ℓ₀ : WithBot ℝ) (cylTop (0 < r i) ℓ₀ (glLength (parGl o.T (r i, P' i))))) (a i) (u i) ∧ ∀ p, vx i (expPolar p) = (a i p, Φ (u i p))) ∧
      ∀ i, IsJCyl J (Ioi ℓ₀) (a' i) (u' i) ∧ ∀ p, vy i (expPolar p) = (a' i p, Φ (u' i p)) := by
  have hloop : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.comp γ.2.smooth).contDiff
  have hper := loopR_per (Φ ∘ γ.1)
  let fx : ι → ℝ × ℝ → Tgt N := fun i => stdEnd (loopR (Φ ∘ γ.1)) o.T o.k (P' i).1 (P' i).2.2.1
  let fy : ι → ℝ × ℝ → Tgt N := fun i => stdEnd (loopR (Φ ∘ γ.1)) (-o.T) (-(o.k : ℤ)) (P' i).2.1 ((P' i).2.2.1 + o.k * (P' i).2.2.2)
  have ex : ∀ i p, ofPolar (fx i) (expPolar p) = fx i p := fun i => ofPolar_expPolar (stdEnd_per_one hper _ _ _ _)
  have ey : ∀ i p, ofPolar (fy i) (expPolar p) = fy i p := fun i => ofPolar_expPolar (stdEnd_per_one hper _ _ _ _)
  have zP : ∀ p, valP (0 : (WeightedOrbit.sc o) 0) p = 0 := fun p => by have := valP_smul_sc (0 : ℝ) (0 : (WeightedOrbit.sc o) 0) p; rwa [zero_smul, zero_smul] at this
  have zN : ∀ p, valN (0 : (WeightedOrbit.sc o) 0) p = 0 := fun p => by have := valN_smul_sc (0 : ℝ) (0 : (WeightedOrbit.sc o) 0) p; rwa [zero_smul, zero_smul] at this
  have eX : ∀ i p, ifX o (Φ ∘ γ.1) (P' i) 0 p = fx i p := fun i p => by rw [ifX, zP, add_zero]
  have eY : ∀ i p, ifY o (Φ ∘ γ.1) (P' i) 0 p = fy i p := fun i p => by rw [ifY, zN, add_zero]
  refine ⟨fun i => ofPolar (fx i), fun i => ofPolar (fy i), fun i p => sgn true * P.T * p.1 + (P' i).1, fun i p => sgn false * P.T * p.1 + (P' i).2.1, fun i p => γ.1 ((sgn true * P.k * p.2 + (P' i).2.2.1 : ℝ) : S1),
    fun i p => γ.1 ((sgn false * P.k * p.2 + ((P' i).2.2.1 + o.k * (P' i).2.2.2) : ℝ) : S1), ?_, fun i t => ?_, fun i => ⟨isJCyl_orbit hP hγ _ _ _ _, fun p => ?_⟩, fun i => ⟨isJCyl_orbit hP hγ _ _ _ _, fun p => ?_⟩⟩
  · filter_upwards [eventually_neck o hr hP' 0] with i hi
    have key : 0 < r i → ∀ p : ℝ × ℝ, fx i p = tShift (expProfile (r i)) (fy i (glLength (parGl o.T (r i, P' i)) - p.1, glTwist (parGl o.T (r i, P' i)) - p.2)) := fun h p => by
      have e2 := stdEnd_rev (k := o.k) hper o.T_pos h hi.1 0 p
      rw [Int.cast_zero, add_zero] at e2
      simp only [fx, fy]
      rw [e2]
      exact Prod.ext (by simp only [tShift, Prod.fst_sub]; ring) (by simp only [tShift, Prod.snd_sub, sub_zero])
    refine ⟨fun _ p _ => ⟨by rw [ex, eX], by rw [ey, eY]⟩, fun h p _ _ => ?_, fun h p _ _ => by rw [ex, ey]; exact key h p⟩
    rw [ex, ifNeck, eX, eY, ← key h p, ← add_smul, add_comm (β _), hβ.symm, one_smul]
  · simp only [ey]
    have b3 : Continuous fun s : ℝ => fy i (s, t) := (contDiff_stdEnd hloop _ _ _ _).continuous.comp (by fun_prop)
    exact (b3.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine (ex i p).trans ?_
    refine Prod.ext (by simp only [fx, stdEnd, sgn_true, one_mul, hoT]) ?_
    change Φ (γ.1 _) = Φ (γ.1 _)
    rw [hok, sgn_true, one_mul]; rfl
  · refine (ey i p).trans ?_
    refine Prod.ext (by simp only [fy, stdEnd, sgn_false, neg_one_mul, hoT]) ?_
    change Φ (γ.1 _) = Φ (γ.1 _)
    rw [hok, sgn_false, neg_one_mul]; push_cast; rfl

end Hol

end SFT
