import SFT.Fredholm.LinearizedMap
import SFT.Fredholm.FrameExtension
import SFT.ReebTube

/-!
# Every map with asymptotic limits has an adapted trivialization of `v^* ξ`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.5 and §1.7.
Let `ũ = (a, v) : ℝ × S¹ → ℝ × Q` be asymptotic to `P₊` and `P₋` (`SFT.Fredholm.AsymMap`).

* `Ambient.xiJ`: on `T(Φ(Q))` the smooth family `𝒦(Φ(q))` is `J ∘ π`, `π` the projection to `ξ` along `R`; so `𝒦³ = -𝒦` and the image is `ξ`.
* **`AsymMap.exists_triv`**: there is a complex trivialization of `v^* ξ` over the cylinder which is asymptotic to that of `φ₋` for `s → -∞`, and to that of
  `φ₊` twisted by a smooth loop `β₊` in the unitary group for `s → ∞`.

Together with `SFT.Fredholm.AsymMap.index` this gives the index of the linearized operator for every such map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace ContDiff
open SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P Pm Pp : PeriodicOrbit E Q}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φ φm φp : SpecialCoord J J₀}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {δ : ℕ → ℝ}

/-! ### The frame along a periodic orbit -/

theorem _root_.SFT.SpecialCoord.D_add_nat (φ : SpecialCoord J J₀) (k : ℕ) (r : ℝ) : φ.D (r + k, 0) = φ.D (r, 0) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, ← ih, ← φ.D_add_one (φ.axis_mem (r + k)), Prod.mk_add_mk, add_zero]

theorem coe_add_nat (k : ℕ) (t θ : ℝ) : ((k * (t + 1) + θ : ℝ) : S¹) = ((k * t + θ : ℝ) : S¹) := by
  rw [show (k * (t + 1) + θ : ℝ) = (k * t + θ) + (k : ℕ) • (1 : ℝ) by simp; ring, AddCircle.coe_add, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem exists_D_eq (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (r : ℝ) {η : E} (hη : η ∈ H.xi (φ.loop (r : S¹))) : ∃ w, φ.D (r, 0) (0, w) = η := by
  obtain ⟨⟨h, w⟩, e⟩ := (φ.bij _ (φ.axis_mem r)).2 η
  have e1 : φ.D (r, 0) (h, w) = η := e
  rw [SpecialCoord.D_apply (hφ.solves hP)] at e1
  have h1 : H.lam (φ.loop (r : S¹)) ![η] = 0 := H.mem_xi.1 hη
  have h2 : H.lam (φ.loop (r : S¹)) ![φ.D (r, 0) (0, w)] = 0 := H.mem_xi.1 (φ.xi r w)
  have h3 : P.minPeriod ≠ 0 := P.minPeriod_pos.ne'
  rw [← e1, H.lam_add, H.lam_smul, H.lam_reeb, h2, mul_one, add_zero] at h1
  rw [h1, zero_smul, zero_add] at e1
  exact ⟨w, e1⟩

theorem injective_Dinr (φ : SpecialCoord J J₀) (r : ℝ) : Injective ((φ.D (r, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)) := fun _ _ h =>
  (Prod.ext_iff.1 ((φ.bij _ (φ.axis_mem r)).1 h)).2

theorem finrank_eq_xi [T2Space Q] (hP : IsReebOrbit H P) (hφ : φ.IsFor P) : finrank ℝ F = 2 * (n - 1) := by
  have h : LinearMap.range ((φ.D (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)).toLinearMap = H.xi (φ.loop ((0 : ℝ) : S¹)) := le_antisymm
    (by rintro _ ⟨w, rfl⟩; exact φ.xi 0 w) fun η hη => exists_D_eq hP hφ 0 hη
  rw [← finrank_xi H (φ.loop ((0 : ℝ) : S¹)), ← h, LinearMap.finrank_range_of_inj (injective_Dinr φ 0)]

/-- **The frame of `γ^* ξ` in `ℝ^ι`**, `t ↦ TΦ Tφ⁻¹(k t + θ, 0)(0, ·)`. -/
def orbM (Φ : Q → ι → ℝ) (φ : SpecialCoord J J₀) (k : ℕ) (θ t : ℝ) : F →L[ℝ] (ι → ℝ) :=
  (tanMap E Φ (φ.loop ((k * t + θ : ℝ) : S¹))).comp ((φ.D (k * t + θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F))

theorem contDiff_orbM (hΦ : IsProperEmbedding E Φ) (φ : SpecialCoord J J₀) (k : ℕ) (θ : ℝ) : ContDiff ℝ ∞ (orbM Φ φ k θ) := by
  have h : orbM Φ φ k θ = fun t : ℝ => (fderiv ℝ (hΦ.orbitChart φ.loop).psi (k * t + θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F) :=
    funext fun t => ContinuousLinearMap.ext fun w => ((hΦ.orbitChart φ.loop).fderiv_psi ((hΦ.orbitChart φ.loop).axis_mem _) _).symm
  rw [h]
  have h1 : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ (hΦ.orbitChart φ.loop).psi (k * t + θ, 0) := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := fderiv ℝ (hΦ.orbitChart φ.loop).psi) (f := fun t : ℝ => ((k * t + θ : ℝ), (0 : F))) t
      (((hΦ.orbitChart φ.loop).contDiffAt_psi ((hΦ.orbitChart φ.loop).axis_mem _)).fderiv_right (by simp))
      (((contDiff_const.mul contDiff_id).add contDiff_const).prodMk contDiff_const).contDiffAt
  exact h1.clm_comp contDiff_const

theorem orbM_add_one (k : ℕ) (θ t : ℝ) : orbM Φ φ k θ (t + 1) = orbM Φ φ k θ t := by
  have h : φ.D (k * (t + 1) + θ, 0) = φ.D (k * t + θ, 0) := by rw [show (k * (t + 1) + θ : ℝ) = (k * t + θ) + k by ring, φ.D_add_nat]
  rw [orbM, orbM, h, coe_add_nat]

theorem injective_orbM (𝒜 : Ambient J Φ) (k : ℕ) (θ t : ℝ) : Injective (orbM Φ φ k θ t) := (𝒜.injective_tan _).comp (injective_Dinr φ _)

/-! ### The complex structure of `ξ` in the ambient space -/

namespace Ambient

variable (𝒜 : Ambient J Φ)

/-- `𝒦(y) = pr₂ 𝐉(y)(0, 𝐏(y) ·)`. -/
def xiJ (y : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp ((𝒜.A y).comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)))).comp (𝒜.pr y)

theorem contDiff_xiJ : ContDiff ℝ ∞ 𝒜.xiJ := (contDiff_const.clm_comp (𝒜.smooth_A.clm_comp contDiff_const)).clm_comp 𝒜.smooth_pr

/-- On the tangent spaces `𝒦 = J ∘ π`. -/
theorem xiJ_tan (q : Q) (η : E) : 𝒜.xiJ (Φ q) (tanMap E Φ q η) = tanMap E Φ q (J.J q η) := by
  have h : 𝒜.xiJ (Φ q) (tanMap E Φ q η) = (𝒜.A (Φ q) (0, 𝒜.pr (Φ q) (tanMap E Φ q η))).2 := rfl
  rw [h, 𝒜.pr_tan, 𝒜.ext_A, J.Jtilde_apply]; simp

theorem xiJ_mem (q : Q) (w : ι → ℝ) : ∃ η, 𝒜.xiJ (Φ q) w = tanMap E Φ q (J.J q η) := by
  obtain ⟨η, h⟩ := 𝒜.pr_mem q w
  refine ⟨η, ?_⟩
  have h2 : 𝒜.xiJ (Φ q) w = (𝒜.A (Φ q) (0, 𝒜.pr (Φ q) w)).2 := rfl
  rw [h2, h, 𝒜.ext_A, J.Jtilde_apply]; simp

theorem xiJ_cube (q : Q) (w : ι → ℝ) : 𝒜.xiJ (Φ q) (𝒜.xiJ (Φ q) (𝒜.xiJ (Φ q) w)) = -𝒜.xiJ (Φ q) w := by
  obtain ⟨η, h⟩ := 𝒜.xiJ_mem q w
  rw [h, xiJ_tan, xiJ_tan, J.sq q _ (J.mem_xi q η), map_neg]

theorem finrank_xiJ [T2Space Q] (q : Q) : finrank ℝ (LinearMap.range (𝒜.xiJ (Φ q)).toLinearMap) = 2 * (n - 1) := by
  have h : LinearMap.range (𝒜.xiJ (Φ q)).toLinearMap = LinearMap.range ((tanMap E Φ q).toLinearMap.comp (H.xi q).subtype) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      obtain ⟨η, h⟩ := 𝒜.xiJ_mem q w
      exact ⟨⟨_, J.mem_xi q η⟩, h.symm⟩
    · rintro _ ⟨⟨η, hη⟩, rfl⟩
      exact ⟨tanMap E Φ q (-J.J q η), (𝒜.xiJ_tan q _).trans (by rw [map_neg, J.sq q η hη, neg_neg]; rfl)⟩
  rw [h, LinearMap.finrank_range_of_inj (fun a b e => Subtype.ext (𝒜.injective_tan q e)), finrank_xi H q]

theorem xiJ_orbM (k : ℕ) (θ t : ℝ) (w : F) : 𝒜.xiJ (Φ (φ.loop ((k * t + θ : ℝ) : S¹))) (orbM Φ φ k θ t w) = orbM Φ φ k θ t (J₀.J w) := by
  refine (𝒜.xiJ_tan _ _).trans (congrArg (tanMap E Φ _) (φ.complex _ w))

end Ambient

/-! ### Frames near the ends -/

theorem endLim_cpr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {I : Set ℝ} {K : ℝ × ℝ → V →L[ℝ] V} {k : ℝ → V →L[ℝ] V}
    (hK : EndLim δ I K k) {M : ℝ → F →L[ℝ] V} (hM : ContDiff ℝ ∞ M) (h : ∀ t v, k t (M t v) = M t (J₀.J v)) : EndLim δ I (fun x => cpr J₀ K x (M x.2)) M := by
  have hM' := EndLim.of_t (I := I) hK.pos hM
  have h1 := (EndLim.const (I := I) hK.pos (1 / 2 : ℝ)).smul ((hK.clm_comp (hK.clm_comp hM')).neg.sub (hK.clm_comp (hM'.clm_comp (EndLim.const hK.pos J₀.J))))
  exact h1.congr rfl (funext fun t => (cpr_eq (K := fun x : ℝ × ℝ => k x.2) (x := (0, t)) (h t)).symm)

/-- Near the end the frame is injective. -/
theorem exists_injective {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {I : Set ℝ} {X : ℝ × ℝ → F →L[ℝ] V} {M : ℝ → F →L[ℝ] V}
    (h : EndLim δ I X M) (hp : ∀ s t, X (s, t + 1) = X (s, t)) (hi : ∀ t, Injective (M t)) : ∃ R, 0 ≤ R ∧ ∀ s ∈ I, R ≤ |s| → ∀ t, Injective (X (s, t)) := by
  obtain ⟨ε, hε, hs⟩ := (isCompact_Icc.image h.smooth_lim.continuous).exists_cthickening_subset_open (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := F) (F := V))
    (by rintro _ ⟨t, -, rfl⟩; exact hi t : M '' Icc (0 : ℝ) 1 ⊆ _)
  obtain ⟨R, hR, h1⟩ := h.exists_near hε
  refine ⟨R, hR, fun s hs' hsR t => ?_⟩
  rw [per_fract hp]
  refine hs (Metric.mem_cthickening_of_dist_le _ (M (Int.fract t)) _ _ ⟨_, fract_mem' t, rfl⟩ ?_)
  rw [dist_eq_norm]
  exact h1 (s, Int.fract t) ⟨hs', fract_mem' t⟩ hsR

namespace AsymMap

variable (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ)

include 𝒜 in
/-- **Every map with asymptotic limits has an adapted trivialization of `v^* ξ`**, with `β₋ = 1`. -/
theorem exists_triv [T2Space Q] (hPp : IsReebOrbit H Pp) (hφp : φp.IsFor Pp) : ∃ 𝓉 : u.Triv, 𝓉.βm = UnitaryLoop.one J₀ := by
  let K : ℝ × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun x => 𝒜.xiJ (Φ (u.v x))
  have Kp : EndLim δ (Ici 0) K _ := u.lim_vp.comp 𝒜.contDiff_xiJ
  have Km : EndLim δ (Iic 0) K _ := u.lim_vm.comp 𝒜.contDiff_xiJ
  have hK : IsCField K := ⟨Kp.smooth, fun s t => by simp only [K, u.per_v], fun x w => 𝒜.xiJ_cube _ w⟩
  have sp := contDiff_orbM 𝒜.emb φp Pp.k u.θp
  have sm := contDiff_orbM 𝒜.emb φm Pm.k u.θm
  have hY := isCMap_cpr (J₀ := J₀) hK sp (orbM_add_one _ _)
  have hX := isCMap_cpr (J₀ := J₀) hK sm (orbM_add_one _ _)
  have lY := endLim_cpr (J₀ := J₀) Kp sp fun t w => 𝒜.xiJ_orbM _ _ t w
  have lX := endLim_cpr (J₀ := J₀) Km sm fun t w => 𝒜.xiJ_orbM _ _ t w
  obtain ⟨R₁, r1, i1⟩ := exists_injective lY hY.per (injective_orbM 𝒜 _ _)
  obtain ⟨R₂, r2, i2⟩ := exists_injective lX hX.per (injective_orbM 𝒜 _ _)
  obtain ⟨G, β, g1, g2, g3, g4, g5⟩ := exists_patchedFrame hK (fun x => (𝒜.finrank_xiJ _).trans (finrank_eq_xi hPp hφp).symm) hX hY (A := -R₂) (B := R₁) (by linarith)
    (fun s hs t => i2 s (by change s ≤ 0; linarith) (by rw [abs_of_nonpos (by linarith)]; linarith) t)
    (fun s hs t => i1 s (by change 0 ≤ s; linarith) (by rw [abs_of_nonneg (by linarith)]; exact hs) t)
  have hG : ∀ x w, ∃ η ∈ H.xi (u.v x), G x w = tanMap E Φ (u.v x) η := fun x w => by
    obtain ⟨η, h⟩ := 𝒜.xiJ_mem (u.v x) (G x (-J₀.J w))
    refine ⟨_, J.mem_xi _ η, ?_⟩
    refine Eq.trans ?_ h
    have := g1.complex x (-J₀.J w)
    rw [map_neg J₀.J, J₀.sq, neg_neg] at this
    exact this.symm
  have he : ∀ x, ∃ e : F →L[ℝ] E, ∀ w, tanMap E Φ (u.v x) (e w) = G x w := fun x => by
    obtain ⟨g, hg⟩ := (tanMap E Φ (u.v x)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (𝒜.injective_tan _))
    refine ⟨(g ∘ₗ (G x).toLinearMap).toContinuousLinearMap, fun w => ?_⟩
    obtain ⟨η, -, h⟩ := hG x w
    change tanMap E Φ (u.v x) (g (G x w)) = _
    rw [h]
    exact congrArg (tanMap E Φ (u.v x)) (LinearMap.congr_fun hg η)
  choose e he using he
  have heq : ∀ x, (tanMap E Φ (u.v x)).comp (e x) = G x := fun x => ContinuousLinearMap.ext (he x)
  have em : ∀ x w, e x w ∈ H.xi (u.v x) := fun x w => by
    obtain ⟨η, h1, h2⟩ := hG x w
    rwa [𝒜.injective_tan _ ((he x w).trans h2)]
  have ei : ∀ x, Injective (e x) := fun x w w' h => g3 x (by rw [← he, ← he, h])
  refine ⟨{ e := e, mem := em, inj := ei, surj := fun x η hη => ?_, complex := fun x w => ?_, per := fun s t => ?_, βm := UnitaryLoop.one J₀, βp := β,
            smooth_m := UnitaryLoop.isSmooth_one, smooth_p := g2, lim_p := ?_, lim_m := ?_ }, rfl⟩
  · have h1 : LinearMap.range (e x).toLinearMap = H.xi (u.v x) := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨w, rfl⟩; exact em x w)
      (by rw [LinearMap.finrank_range_of_inj (ei x), finrank_xi, finrank_eq_xi hPp hφp])
    rw [← h1] at hη
    exact hη
  · refine 𝒜.injective_tan (u.v x) ?_
    rw [← 𝒜.xiJ_tan, he, he]
    exact g1.complex x w
  · refine ContinuousLinearMap.ext fun w => 𝒜.injective_tan (u.v (s, t)) ?_
    have h1 := he (s, t + 1) w
    rw [u.per_v, g1.per, ← he (s, t) w] at h1
    exact h1
  · have h1 : EndLim δ (Ici 0) (fun x => (cpr J₀ K x (orbM Φ φp Pp.k u.θp x.2)).comp (β.U (x.2 : S¹))) fun t => (orbM Φ φp Pp.k u.θp t).comp (β.U (t : S¹)) :=
      lY.clm_comp (EndLim.of_t lY.pos g2)
    refine (h1.of_eq g1.smooth (R := R₁ + 2) (fun x hx hR => ?_) ?_).congr (funext heq) rfl
    · rw [abs_of_nonneg hx] at hR
      exact g5 x.1 hR.le x.2
    · have : {s : ℝ | s ∈ Ici (0 : ℝ) ∧ R₁ + 2 < |s|} = Ioi (R₁ + 2) := by
        ext s; constructor
        · rintro ⟨h, h'⟩; rwa [abs_of_nonneg h] at h'
        · intro h; have h' : R₁ + 2 < s := h
          exact ⟨by change 0 ≤ s; linarith, h'.trans_le (le_abs_self s)⟩
      rw [this]; exact isOpen_Ioi
  · refine (lX.of_eq g1.smooth (R := R₂ + 1) (fun x hx hR => ?_) ?_).congr (funext heq) (funext fun t => ContinuousLinearMap.ext fun w => rfl)
    · rw [abs_of_nonpos hx] at hR
      exact g4 x.1 (by linarith) x.2
    · have : {s : ℝ | s ∈ Iic (0 : ℝ) ∧ R₂ + 1 < |s|} = Iio (-(R₂ + 1)) := by
        ext s; constructor
        · rintro ⟨h, h'⟩; rw [abs_of_nonpos h] at h'; change s < _; linarith
        · intro h; have h' : s < -(R₂ + 1) := h
          exact ⟨by change s ≤ 0; linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
      rw [this]; exact isOpen_Iio

end AsymMap

end SFT.Fredholm
