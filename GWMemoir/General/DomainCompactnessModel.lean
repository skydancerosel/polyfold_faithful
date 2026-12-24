import GWMemoir.General.DomainCompactnessNeckParam
import GWMemoir.General.DiskStructureExists

/-!
# Convergence of covers over a model plane

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

* `AnnulusPiece.le_of_card`: the number of sheets of a component.
* **`exists_gluedSeq_at`**: if the surfaces `Y_n` are homeomorphic over the model plane, then for large
  `n` they are glued surfaces of one noded surface, with parameters converging to `0` and structures
  converging to the structure of the noded surface.
* **`exists_gluedSeq_of_sphereMaps`**: a sequence of surfaces with maps to the sphere of bounded degree
  and a fixed number of special values has a subsequence of this form.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function

noncomputable section

namespace GWMemoir.General

variable {m : ℕ}

/-! ## 1. Preparations -/

section Pieces

variable {B V V' : Type} [TopologicalSpace B] [TopologicalSpace V] [TopologicalSpace V'] {e : ℂ → B}
  {p : ℂ} {J : Set ℝ} {q : V → B} {k : ℕ} {g : ℂ → V}

/-- **The number of sheets** of a component is at most the number of points in the fibre. -/
theorem AnnulusPiece.le_of_card (hJ : IsRadii J) (h : AnnulusPiece e p J q k g) {D : ℕ}
    (hf : ∀ z ∈ ringIn e p J, (q ⁻¹' {z}).Finite ∧ (q ⁻¹' {z}).ncard ≤ D) : k ≤ D := by
  classical
  obtain ⟨r, hr⟩ := hJ.nonempty
  have hz : e (p + (r : ℂ)) ∈ ringIn e p J := ⟨r, by
    change ‖(r : ℂ)‖ ^ 1 ∈ J
    rw [pow_one, Complex.norm_real, Real.norm_of_nonneg (hJ.pos r hr).le]; exact hr, rfl⟩
  obtain ⟨v, hv, hvz⟩ := h.meets hJ hz
  obtain ⟨h1, h2⟩ := hf _ hz
  have hv0 := hJ.ne_zero h.pos hv
  have hprim := Complex.isPrimitiveRoot_exp k h.pos
  set R := Polynomial.nthRootsFinset k (1 : ℂ) with hR
  have hRm : ∀ u ∈ R, u ^ k = 1 := fun u hu =>
    (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero h.pos) (1 : ℂ)).1 hu
  have hun : ∀ u ∈ R, u * v ∈ radial J k := fun u hu => by
    rw [mem_radial, norm_mul, mul_pow, ← norm_pow, hRm u hu, norm_one, one_mul]; exact hv
  have h3 : (fun u => g (u * v)) '' (R : Set ℂ) ⊆ q ⁻¹' {e (p + (r : ℂ))} := by
    rintro _ ⟨u, hu, rfl⟩
    change q (g (u * v)) = _
    rw [h.proj _ (hun u hu), mul_pow, hRm u hu, one_mul, ← h.proj v hv, hvz]
  have h4 : InjOn (fun u => g (u * v)) (R : Set ℂ) := fun u hu u' hu' he =>
    mul_right_cancel₀ hv0 (h.inj (hun u hu) (hun u' hu') he)
  have h5 := ncard_le_ncard h3 h1
  rw [h4.ncard_image, ncard_coe_finset, hprim.card_nthRootsFinset] at h5
  exact h5.trans h2

/-- The image of a component under a homeomorphism over the base. -/
lemma AnnulusPiece.map_homeomorph (h : AnnulusPiece e p J q k g) (Φ : V ≃ₜ V') {q' : V' → B}
    (hΦ : ∀ y, q' (Φ y) = q y) : AnnulusPiece e p J q' k (fun v => Φ (g v)) :=
  ⟨h.pos, Φ.continuous.comp_continuousOn h.cont, fun v hv => (hΦ _).trans (h.proj v hv),
    fun v hv v' hv' he => h.inj hv hv' (Φ.injective he), by
      rw [show (fun v => Φ (g v)) '' radial J k = Φ '' (g '' radial J k) by rw [image_image]]
      exact Φ.isOpenMap _ h.isOpen⟩

end Pieces

/-! ## 2. Convergence -/

section Model

variable {I : Type} [Finite I] {b : ℕ → I → ℂ} (M : PlaneModel b) {D : ℕ} {Y : ℕ → NodalSurface m}
  {f : ∀ n, (Y n).S → OnePoint ℂ}

/-- The radii of the larger annulus. -/
private def big (e : Fin M.K) : Set ℝ := Ioo ((M.neck e).t' / 2) (2 * (M.neck e).t)

private lemma isRadii_big (e : Fin M.K) : IsRadii (big M e) :=
  isRadii_Ioo (by linarith [(M.neck e).pos]) (by linarith [(M.neck e).pos, (M.neck e).lt])

private lemma mem_cls {e : Fin M.K} {u : ℂ} (hu : ‖u‖ ∈ big M e) : (M.neck e).p + u ∈ (M.neck e).cls := by
  change _ ≤ ‖_‖ ∧ ‖_‖ ≤ _
  rw [add_sub_cancel_left]; exact ⟨hu.1.le, hu.2.le⟩

private lemma not_mem_F {e : Fin M.K} {z : ℂ} (hz : z ∈ (M.neck e).cls) : z ∉ range M.F := by
  rintro ⟨i, rfl⟩
  exact disjoint_left.1 (M.neck_ball e i) hz (Metric.mem_closedBall_self M.ε_pos.le)

private lemma ring_subset (e : Fin M.K) :
    ringIn ((↑) : ℂ → OnePoint ℂ) (M.neck e).p (big M e) ⊆ ((↑) : ℂ → OnePoint ℂ) '' (range M.F)ᶜ := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_radial, pow_one] at hu
  exact ⟨_, not_mem_F M (mem_cls M hu), rfl⟩

private lemma isCompact_mid (e : Fin M.K) : IsCompact (M.mid e) :=
  Metric.isCompact_of_isClosed_isBounded (M.isClosed_mid e)
    (Metric.isBounded_closedBall (x := (M.neck e).p) (r := (M.neck e).t / 2) |>.subset fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2)

private lemma isCompact_cls (e : Fin M.K) : IsCompact (M.neck e).cls :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le (f := fun _ => (M.neck e).t' / 2) (g := fun z : ℂ => ‖z - (M.neck e).p‖) continuous_const
      (by fun_prop)).inter (isClosed_le (f := fun z : ℂ => ‖z - (M.neck e).p‖) (g := fun _ => 2 * (M.neck e).t)
        (by fun_prop) continuous_const))
    (Metric.isBounded_closedBall (x := (M.neck e).p) (r := 2 * (M.neck e).t) |>.subset fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2)

variable {M}

/-- Convergence to `0` of the `k`-th powers. -/
private lemma tendsto_of_pow {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) {k : ℕ} (hk : k ≠ 0)
    (h : Tendsto (fun n => x n ^ k) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have h1 := h.rpow_const (p := (k : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hk))] at h1
  exact h1.congr fun n => Real.pow_rpow_inv_natCast (hx n) hk

/-- **Convergence over a model plane**, with a reference surface whose necks are thin. -/
theorem exists_gluedSeq_at (hΨ : ∀ n, ∀ z ∈ M.reg, PlaneReg (M.Ψ n) z)
    (hf : ∀ n, SphereMap (Y n) (f n) (range (b n)) D) (o : ℕ) (Φ : ∀ n, (Y o).S ≃ₜ (Y n).S)
    (hΦ : ∀ n y, toModel (M.Ψ n) (f n) (Φ n y) = toModel (M.Ψ o) (f o) y)
    (hmark : ∀ n l, Φ n ((Y o).marked l) = (Y n).marked l)
    (hnode : ∀ n, Sym2.map (Φ n) '' (Y o).nodes = (Y n).nodes)
    (hthin : ∀ e, (M.neck e).a' o * (M.neck e).t' / ((M.neck e).a o * (M.neck e).t) < (1 / 4) ^ D) :
    ∃ n₀, Nonempty (GluedSeq fun n => Y (n + n₀)) := by
  classical
  let X : NodalSurface m := Y o
  set q : X.S → OnePoint ℂ := toModel (M.Ψ o) (f o) with hq
  have hC : PlaneCover q (range M.F) D := (hf o).planeCover_model M
  have hCn : ∀ n, PlaneCover (toModel (M.Ψ n) (f n)) (range M.F) D := fun n => (hf n).planeCover_model M
  have he : IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
  obtain ⟨κ, κ', hκ, hκj, hκ'j, hκlim⟩ := exists_structures (M := M) (hf o) hΨ
  -- the components over the necks
  have hdec := fun e => exists_annulus_decomposition (isRadii_big M e) he (hC.cover.mono (ring_subset M e))
    fun z _ => hC.finite z
  choose E kk gg hE1 hE2 hE3 using hdec
  let ι : Type := Σ e : Fin M.K, {x // x ∈ E e}
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let N := Fintype.card ι
  let ev : Fin N → Fin M.K := fun i => (σ i).1
  let G : Fin N → ℂ → X.S := fun i => gg (ev i) (σ i).2.1
  let k : Fin N → ℕ := fun i => kk (ev i) (σ i).2.1
  let t : Fin N → ℝ := fun i => (M.neck (ev i)).t
  let t' : Fin N → ℝ := fun i => (M.neck (ev i)).t'
  have ht' : ∀ i, 0 < t' i := fun i => (M.neck (ev i)).pos
  have ht : ∀ i, 4 * t' i < t i := fun i => (M.neck (ev i)).lt
  have hG : ∀ i, AnnulusPiece (↑) (M.neck (ev i)).p (Ioo (t' i / 2) (2 * t i)) q (k i) (G i) :=
    fun i => (hE1 (ev i) _ (σ i).2.2).1
  have hkD : ∀ i, k i ≤ D := fun i => (hG i).le_of_card (isRadii_big M (ev i)) fun z hz =>
    ⟨hC.finite z, hC.card z (ring_subset M _ hz)⟩
  have hGcls : ∀ i, ∀ v ∈ radial (Ioo (t' i / 2) (2 * t i)) (k i), (M.neck (ev i)).p + v ^ k i ∈ (M.neck (ev i)).cls :=
    fun i v hv => mem_cls M (by rw [norm_pow]; exact hv)
  have hGdisj : ∀ i i', i ≠ i' → Disjoint (G i '' radial (Ioo (t' i / 2) (2 * t i)) (k i))
      (G i' '' radial (Ioo (t' i' / 2) (2 * t i')) (k i')) := by
    intro i i' hne
    by_cases h1 : ev i = ev i'
    · have key : ∀ (a a' : ι), a ≠ a' → a.1 = a'.1 → Disjoint (gg a.1 a.2.1 '' radial (big M a.1) (kk a.1 a.2.1))
          (gg a'.1 a'.2.1 '' radial (big M a'.1) (kk a'.1 a'.2.1)) := by
        rintro ⟨e, x⟩ ⟨e', x'⟩ hne h2
        obtain rfl : e = e' := h2
        exact hE2 e _ x.2 _ x'.2 fun h3 => hne (by rw [Subtype.ext h3])
      exact key _ _ (fun h => hne (σ.injective h)) h1
    · refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h2⟩
      have h3 := congrArg q h2
      rw [(hG i').proj v' hv', (hG i).proj v hv] at h3
      have h4 := OnePoint.coe_injective h3
      exact disjoint_left.1 (M.neck_disjoint _ _ h1) (hGcls i v hv) (h4 ▸ hGcls i' v' hv')
  have hGcov : ∀ (e : Fin M.K) (y : X.S), q y ∈ ringIn (↑) (M.neck e).p (big M e) →
      ∃ i, ev i = e ∧ y ∈ G i '' radial (Ioo (t' i / 2) (2 * t i)) (k i) := by
    intro e y hy
    obtain ⟨x, hx, h1⟩ := hE3 e y hy
    obtain ⟨i, hi⟩ := σ.surjective ⟨e, x, hx⟩
    refine ⟨i, congrArg Sigma.fst hi, ?_⟩
    change y ∈ gg (σ i).1 (σ i).2.1 '' radial (big M (σ i).1) (kk (σ i).1 (σ i).2.1)
    rw [hi]; exact h1
  have hsub : ∀ i, radial (Ioo (t' i) (t i)) (k i) ⊆ radial (Ioo (t' i / 2) (2 * t i)) (k i) := fun i v hv =>
    ⟨by linarith [hv.1, ht' i], by linarith [hv.2, ht i, ht' i]⟩
  -- the points over the necks
  have hopn : ∀ (e : Fin M.K) (y : X.S) (z : ℂ), q y = z → z ∈ (M.neck e).opn →
      ∃ i, y ∈ G i '' radial (Ioo (t' i) (t i)) (k i) := by
    intro e y z hy hz
    have h1 : q y = ((M.neck e).p + (z - (M.neck e).p) : ℂ) := by rw [hy, add_sub_cancel]
    obtain ⟨i, rfl, v, hv, h2⟩ := hGcov e y (by
      rw [h1, mem_ringIn he.injective]
      exact ⟨by linarith [hz.1, (M.neck e).pos], by linarith [hz.2, (M.neck e).pos, (M.neck e).lt]⟩)
    refine ⟨i, v, ?_, h2⟩
    have h3 := (hG i).proj v hv
    rw [h2, hy] at h3
    have h4 : z - (M.neck (ev i)).p = v ^ k i := by rw [OnePoint.coe_injective h3, add_sub_cancel_left]
    rw [mem_radial, ← norm_pow, ← h4]; exact hz
  have hopn' : ∀ i, ∀ v ∈ radial (Ioo (t' i) (t i)) (k i), (M.neck (ev i)).p + v ^ k i ∈ (M.neck (ev i)).opn := by
    intro i v hv
    change _ < ‖_‖ ∧ ‖_‖ < _
    rw [add_sub_cancel_left, norm_pow]; exact hv
  -- outside of the compact set
  have hoffc : ∀ i, ∀ y ∈ G i '' radial (Ioo (t' i) (t i)) (k i), y ∉ M.overCpt q := by
    rintro i _ ⟨v, hv, rfl⟩ ⟨z, hz, h1⟩
    rw [(hG i).proj v (hsub i hv)] at h1
    exact hz.2.2 _ (OnePoint.coe_injective h1 ▸ hopn' i v hv)
  -- the coordinates of the reference surface
  have hBn : ∀ n e, ∀ u : ℂ, ‖u‖ ∈ big M e → M.Ψ n ((M.neck e).p + u) ∉ range (b n) := by
    rintro n e u hu ⟨i, hi⟩
    exact not_mem_F M (mem_cls M hu) ⟨i, (M.Ψ n).injective (by rw [M.map_F, hi])⟩
  have hpar : ∀ n, ∀ i, ∃ (γ : ℂ → (Y n).S) (d : ℂ), d ≠ 0 ∧
      ‖d‖ ^ k i = (M.neck (ev i)).a' n * t' i / ((M.neck (ev i)).a n * t i) ∧
      NeckParam (Y n) (fun v => Φ n (G i v)) (k i) (t i) (t' i) γ d := fun n i =>
    exists_neckParam (hf n) ((M.neck (ev i)).at n) (hCn n).cont (fun y z => toModel_eq_coe)
      ((hCn n).cover.mono (ring_subset M (ev i))) (hCn n).finite (hBn n (ev i))
      ((hG i).map_homeomorph (Φ n) (hΦ n))
  have hpar₀ : ∀ i, ∃ (γ : ℂ → X.S) (d : ℂ), d ≠ 0 ∧
      ‖d‖ ^ k i = (M.neck (ev i)).a' o * t' i / ((M.neck (ev i)).a o * t i) ∧
      NeckParam X (G i) (k i) (t i) (t' i) γ d := fun i =>
    exists_neckParam (hf o) ((M.neck (ev i)).at o) hC.cont (fun y z => toModel_eq_coe)
      (hC.cover.mono (ring_subset M (ev i))) hC.finite (hBn o (ev i)) (hG i)
  choose γ d hd0 hdk hγ using hpar
  choose γ₀ d₀ hd₀ hdk₀ hγ₀ using hpar₀
  have hd₀4 : ∀ i, ‖d₀ i‖ < 1 / 4 := fun i => by
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (hG i).pos, hdk₀ i]
    exact (hthin (ev i)).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hkD i))
  have hch := fun i => exists_holChart_of_injOn (X := X) (g := γ₀ i) (O := {z | ‖d₀ i‖ < ‖z‖ ∧ ‖z‖ < 1})
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    (fun z hz => (hγ₀ i).hol z hz.1 hz.2) (hγ₀ i).inj
  choose v hvhol hvt hvs _ hvγ using hch
  have hvs' : ∀ i, (v i).source = G i '' radial (Ioo (t' i) (t i)) (k i) := fun i =>
    (hvs i).trans (hγ₀ i).image
  -- the small disks
  let Sp : Set X.S := (M.overCpt q ∪ ⋃ e, q ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' (M.neck e).cls))ᶜ
  have hSpo : IsOpen Sp := ((M.isClosed_overCpt hC.cont).union (isClosed_iUnion_of_finite fun e =>
    ((isCompact_cls M e).image OnePoint.continuous_coe).isClosed.preimage hC.cont)).isOpen_compl
  have hSp : ∀ y, q y ∉ ((↑) : ℂ → OnePoint ℂ) '' (range M.F)ᶜ → y ∈ Sp := by
    rintro y hy (⟨z, hz, h1⟩ | h1)
    · exact hy ⟨z, M.not_mem_F_of_cpt hz, h1.symm⟩
    · obtain ⟨e, z, hz, h2⟩ := mem_iUnion.1 h1
      exact hy ⟨z, not_mem_F M hz, h2⟩
  have hSps : ∀ i, Disjoint Sp (v i).source := fun i => disjoint_left.2 fun y hy hy' => by
    rw [hvs' i] at hy'
    obtain ⟨w, hw, rfl⟩ := hy'
    exact hy (Or.inr (mem_iUnion.2 ⟨ev i, _, hGcls i w (hsub i hw), ((hG i).proj w (hsub i hw)).symm⟩))
  have hspec : ∀ y, f o y ∉ ((↑) : ℂ → OnePoint ℂ) '' (range (b o))ᶜ →
      q y ∉ ((↑) : ℂ → OnePoint ℂ) '' (range M.F)ᶜ := by
    rintro y hy ⟨z, hz, h1⟩
    refine hy ⟨M.Ψ o z, ?_, (toModel_eq_coe.1 h1.symm).symm⟩
    rintro ⟨i, hi⟩
    exact hz ⟨i, (M.Ψ o).injective (by rw [M.map_F, hi])⟩
  let X' : NodalSurface m := withJ X κ'
  obtain ⟨𝒟, h𝒟⟩ := exists_smallDiskStructure X' (N := fun _ => Sp) fun x =>
    hSpo.mem_nhds (hSp x.1 (hspec x.1 ((hf o).nodes x.1 x.2)))
  have h𝒟' : ∀ x, 𝒟.cdisk x 1 ⊆ Sp := fun x y hy => h𝒟 x hy.1
  have hsource : ∀ i, ∀ y ∈ (v i).source, κ'.J y = X.j.J y := fun i y hy =>
    hκ'j y (hoffc i y (hvs' i ▸ hy))
  let 𝔑 : NeckSystem X' N :=
    { 𝒟 := 𝒟
      v := v
      hol := fun i => ⟨(hvhol i).smooth, (hvhol i).smooth_symm, fun y hy w => by
        have h1 := (hvhol i).holo y hy w
        rw [← hsource i y hy] at h1; exact h1⟩
      s := fun i => √‖d₀ i‖
      s_pos := fun i => Real.sqrt_pos.2 (norm_pos_iff.2 (hd₀ i))
      s_lt := fun i => by
        rw [Real.sqrt_lt' (by norm_num)]; exact (hd₀4 i).trans_eq (by norm_num)
      target := fun i => by rw [hvt i, Real.sq_sqrt (norm_nonneg _)]
      disjoint := fun i i' hne => by
        rw [hvs' i, hvs' i']
        exact (hGdisj i i' hne).mono (image_mono (hsub i)) (image_mono (hsub i'))
      off_disks := fun x i => (hSps i).mono_left (h𝒟' x)
      off_marked := fun l i hl => disjoint_left.1 (hSps i)
        (hSp _ (hspec _ ((hf o).marked l))) hl }
  -- the complement of the middle parts of the necks
  let W : Set X.S := (⋃ e, q ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' M.mid e))ᶜ
  have hWo : IsOpen W := (isClosed_iUnion_of_finite fun e =>
    ((isCompact_mid M e).image OnePoint.continuous_coe).isClosed.preimage hC.cont).isOpen_compl
  have hW : ∀ p, (∀ i, p ∉ (v i).source) → p ∈ W := fun p hp h1 => by
    obtain ⟨e, z, hz, h2⟩ := mem_iUnion.1 h1
    obtain ⟨i, hi⟩ := hopn e p z h2.symm (M.mid_subset_opn e hz)
    exact hp i (hvs' i ▸ hi)
  have hWs : ∀ i, ∀ w ∈ radial (Ioo (t' i) (t i)) (k i), G i w ∈ W → ‖w‖ ^ k i < 2 * t' i ∨ t i / 2 < ‖w‖ ^ k i := by
    intro i w hw h1
    by_contra h2
    push Not at h2
    refine h1 (mem_iUnion.2 ⟨ev i, _, ?_, ((hG i).proj w (hsub i hw)).symm⟩)
    change _ ≤ ‖_‖ ∧ ‖_‖ ≤ _
    rw [add_sub_cancel_left, norm_pow]; exact h2
  -- `Φ_n` is holomorphic
  have hover : ∀ n, ∀ y ∈ M.over q, HolMapAt (withJ X (κ n)) (Y n) (Φ n) y := fun n y hy =>
    holMapAt_of_lift (M := M) (hf o) hΨ (hκ n) (hf n) hy (Φ n).continuous.continuousAt (Eventually.of_forall (hΦ n))
  have hol : ∀ n, ∀ p ∈ W, HolMapAt (withJ X (κ n)) (Y n) (Φ n) p := by
    intro n p hp
    refine holMapAt_of_punctured (X := withJ X (κ n)) (Φ n).continuous.continuousAt ?_
    have h1 := ((hC.finite_special (finite_range M.F)).subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hp),
      mem_nhdsWithin_of_mem_nhds (h1.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with y hy1 hy2 hy3
    refine hover n y ?_
    have h2 : q y ∈ ((↑) : ℂ → OnePoint ℂ) '' (range M.F)ᶜ := by
      by_contra h; exact hy2 ⟨h, hy3⟩
    obtain ⟨z, hz, h3⟩ := h2
    exact ⟨z, fun e h4 => hy1 (mem_iUnion.2 ⟨e, z, h4, h3⟩), hz, h3.symm⟩
  -- the parameters are small
  have hdlim : ∀ i, Tendsto (fun n => ‖d n i‖) atTop (𝓝 0) := fun i => by
    refine tendsto_of_pow (fun n => norm_nonneg _) (hG i).pos ?_
    have h1 := ((M.neck (ev i)).ratio.mul_const (t' i / t i))
    rw [zero_mul] at h1
    refine h1.congr fun n => ?_
    rw [hdk n i, div_mul_div_comm]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
    (hdlim i).eventually (gt_mem_nhds (norm_pos_iff.2 (hd₀ i))))
  refine ⟨n₀, ?_⟩
  have hmap : ∀ a, Nonempty (CoverNeckMap 𝔑 (Y (a + n₀)) (κ (a + n₀))
      fun i => d (a + n₀) i * (‖d₀ i‖ / d₀ i)) := by
    intro a
    refine exists_coverNeckMap 𝔑 (κ := κ (a + n₀)) (Φ (a + n₀)) (G := G) (k := k) (t := t) (t' := t')
      (fun i => (hG i).pos) ht' ht (hd0 _) hd₀ (fun i => Real.sq_sqrt (norm_nonneg _))
      (fun i => hn₀ _ (Nat.le_add_left _ _) i) hvs' (fun i w h1 h2 => ?_) (fun i w h1 h2 => ?_)
      (hγ _) hWo hW hWs (fun p hp => hol _ p (hW p hp)) (hmark _) (hnode _)
    · change v i (G i w) = _
      rw [(hγ₀ i).outer w h1 h2]
      have ht0 : 0 < t i := by linarith [ht i, ht' i]
      have hr := posRoot_pos ht0 (k i)
      refine hvγ i _ ?_
      have h3 : ‖w / (posRoot (k i) (t i) : ℂ)‖ ^ k i = ‖w‖ ^ k i / t i := by
        rw [Complex.norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
          posRoot_pow ht0.le (hG i).pos]
      constructor
      · rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (hG i).pos, h3, lt_div_iff₀ ht0]
        have h4 : ‖d₀ i‖ ^ k i ≤ ‖d₀ i‖ :=
          pow_le_of_le_one (norm_nonneg _) (by linarith [hd₀4 i]) (hG i).pos
        nlinarith [hd₀4 i]
      · rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (hG i).pos, h3, div_lt_one ht0]; exact h2
    · change v i (G i w) = _
      rw [(hγ₀ i).inner w h1 h2]
      have hr := posRoot_pos (ht' i) (k i)
      refine hvγ i _ ?_
      have hd := norm_pos_iff.2 (hd₀ i)
      have h3 : ‖d₀ i * w / (posRoot (k i) (t' i) : ℂ)‖ ^ k i = ‖d₀ i‖ ^ k i * (‖w‖ ^ k i / t' i) := by
        rw [Complex.norm_div, norm_mul, div_pow, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
          posRoot_pow (ht' i).le (hG i).pos]
        ring
      have h5 : 1 < ‖w‖ ^ k i / t' i := by rw [lt_div_iff₀ (ht' i)]; linarith
      have h6 : ‖w‖ ^ k i / t' i < 2 := by rw [div_lt_iff₀ (ht' i)]; exact h2
      have h7 := pow_pos hd (k i)
      constructor
      · rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (hG i).pos, h3]; nlinarith
      · rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (hG i).pos, h3]
        have h4 : ‖d₀ i‖ ^ k i ≤ ‖d₀ i‖ :=
          pow_le_of_le_one (norm_nonneg _) (by linarith [hd₀4 i]) (hG i).pos
        nlinarith [hd₀4 i]
  have Θ := fun a => (hmap a).some
  refine 𝔑.exists_gluedSeq (Z := fun a => Y (a + n₀)) (κ := fun a => κ (a + n₀)) (fun a i p hp => ?_)
    (fun a x p hp => ?_) Θ (hκlim.comp (tendsto_add_atTop_nat n₀)) fun i => ?_
  · change (κ (a + n₀)).J p = κ'.J p
    rw [hκj _ p (hoffc i p (hvs' i ▸ hp)), hsource i p hp]
  · change (κ (a + n₀)).J p = κ'.J p
    have h1 : p ∉ M.overCpt q := fun h => h𝒟' x hp (Or.inl h)
    rw [hκj _ p h1, hκ'j p h1]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((hdlim i).comp (tendsto_add_atTop_nat n₀)).congr fun a => ?_
    rw [comp_apply, norm_mul, Complex.norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hd₀ i)), mul_one]

end Model

/-- **Surfaces with maps to the sphere of bounded degree** and a fixed number of special values: a
subsequence consists of glued surfaces of one noded surface. -/
theorem exists_gluedSeq_of_sphereMaps {I : Type} [Finite I] [Nontrivial I] {b : ℕ → I → ℂ}
    (hb : ∀ n, Injective (b n)) {D : ℕ} {Y : ℕ → NodalSurface m} {f : ∀ n, (Y n).S → OnePoint ℂ}
    (hf : ∀ n, SphereMap (Y n) (f n) (range (b n)) D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (GluedSeq fun n => Y (φ n)) := by
  obtain ⟨φ₁, hφ₁, ⟨M₁⟩⟩ := exists_planeModel b hb
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 M₁.eventually_reg
  have hs : StrictMono fun n : ℕ => n + n₁ := fun _ _ h => Nat.add_lt_add_right h n₁
  let M₂ := M₁.comp hs
  have hsp : ∀ n y, f (φ₁ (n + n₁)) y ∉ ((↑) : ℂ → OnePoint ℂ) '' (range (b (φ₁ (n + n₁))))ᶜ →
      toModel (M₂.Ψ n) (f (φ₁ (n + n₁))) y ∉ ((↑) : ℂ → OnePoint ℂ) '' (range M₂.F)ᶜ := by
    rintro n y hy ⟨z, hz, h1⟩
    refine hy ⟨M₂.Ψ n z, ?_, (toModel_eq_coe.1 h1.symm).symm⟩
    rintro ⟨i, hi⟩
    exact hz ⟨i, (M₂.Ψ n).injective (by rw [M₂.map_F, hi])⟩
  obtain ⟨φ₂, hφ₂, h⟩ := exists_subseq_homeomorph (finite_range M₂.F) (fun n => Y (φ₁ (n + n₁)))
    (fun n => toModel (M₂.Ψ n) (f (φ₁ (n + n₁)))) (fun n => (hf (φ₁ (n + n₁))).planeCover_model M₂)
    (fun n l => hsp n _ ((hf (φ₁ (n + n₁))).marked l)) fun n x hx => hsp n _ ((hf (φ₁ (n + n₁))).nodes x hx)
  let M := M₂.comp hφ₂
  have hreg : ∀ n, ∀ z ∈ M.reg, PlaneReg (M.Ψ n) z := fun n z hz => hn₁ (φ₂ n + n₁) (Nat.le_add_left _ _) z hz
  have hthin : ∀ᶠ o in atTop, ∀ e, (M.neck e).a' o * (M.neck e).t' / ((M.neck e).a o * (M.neck e).t) <
      (1 / 4) ^ D := by
    refine eventually_all.2 fun e => ?_
    have h1 := ((M.neck e).ratio.mul_const ((M.neck e).t' / (M.neck e).t))
    rw [zero_mul] at h1
    refine (h1.congr fun n => ?_).eventually (gt_mem_nhds (by positivity))
    rw [div_mul_div_comm]
  obtain ⟨o, ho⟩ := hthin.exists
  choose Φ hΦ1 hΦ2 hΦ3 using h o
  obtain ⟨n₀, hG⟩ := exists_gluedSeq_at (M := M) (Y := fun n => Y (φ₁ (φ₂ n + n₁)))
    (f := fun n => f (φ₁ (φ₂ n + n₁))) hreg (fun n => hf _) o Φ hΦ1 hΦ2 hΦ3 ho
  exact ⟨fun n => φ₁ (φ₂ (n + n₀) + n₁), fun a a' haa => hφ₁ (hs (hφ₂ (Nat.add_lt_add_right haa n₀))), hG⟩

end GWMemoir.General
