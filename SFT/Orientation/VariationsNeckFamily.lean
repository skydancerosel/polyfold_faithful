import SFT.Orientation.VariationsNeck
import SFT.Orientation.VariationsSmall

/-!
# The estimate for the vector fields on the glued surfaces of a family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `F` be a local family of glued surfaces, `o₀` a parameter with the deformation `0` for which all nodal pairs are glued, and `U` a vector field on `α_{o₀}` with `∂̄U = κ A'`, where `A'` is the variation in the direction `w = (z, e)`.

* **`isGluedForm_neckVar`**: `κ A'` is the form of a twist on the necks and of the deformation `e` off the necks.
* **`exists_family_bound`**: if `U` has the values of a holomorphic field `τ` of the closed surface at the points of `Z`, then `U - τ` and `e` are bounded by `K ε |τ|`, where `ε` bounds the plumbing constants. The constant `K` does not depend on `o₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily SFT.Orientation

noncomputable section

namespace SFT

/-! ## 1. Two changes of the data -/

/-- `NeckField` for a complex structure which is equal to the given one. -/
theorem NeckField.cast {X : NodalSurface 0} {k k' : AlmostComplexStructure E2 X.S} {D : Type} {χ : D → OpenPartialHomeomorph X.S ℂ} {A : Omega01 k} {A' : Omega01 k'} {H : D → ℂ → ℂ} {V : X.S → E2} (e : k = k') (hA : ∀ p, A.val p = A'.val p) (h : NeckField χ A H V) : NeckField χ A' H V := by
  subst e
  have : A = A' := Omega01.ext fun x v => by rw [hA x]
  exact this ▸ h

/-- **The variations multiplied by a number** `κ ≠ 0`. -/
def DomainVar.cmul {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {Z : Set M} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (𝒱 : DomainVar k Z V) {κ : ℂ} (hκ : κ ≠ 0) : DomainVar k Z V where
  A :=
    { toFun := fun v => κ • 𝒱.A v
      map_add' := fun v w => by rw [map_add, smul_add]
      map_smul' := fun r v => by rw [map_smul]; exact smul_comm _ _ _ }
  off v x hx := (𝒱.off v x hx).mono fun y hy => ContinuousLinearMap.ext fun w => by
    change (κ • 𝒱.A v).val y w = _
    rw [Omega01.smul_apply, hy]; simp
  bij := by
    have e : (fun v => General.H1.mk k Z (κ • 𝒱.A v)) = (fun a : General.H1 k Z => κ • a) ∘ fun v => General.H1.mk k Z (𝒱.A v) := funext fun v => DomainVar.mk_smul _ _
    change Bijective fun v => General.H1.mk k Z (κ • 𝒱.A v)
    rw [e]
    exact (MulAction.bijective (Units.mk0 κ hκ)).comp 𝒱.bij

/-! ## 2. The variation of a glued surface -/

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α}

/-- The variation of the structures `j(v)` at the points off the necks. -/
theorem differentiableAt_defo (o₀ : F.O) (p : α.X.S) : DifferentiableAt ℝ (fun v => (F.𝔡.j v).J p) o₀.1.2 := (SmoothFamilyAt.contDiffAt (F.smoothJ o₀) p).differentiableAt (by simp)

/-- On the discs the structures `j(v)` do not change. -/
theorem fderiv_defo_disc (o₀ : F.O) {x : nodalPts α.X} {p : α.X.S} (hp : p ∈ F.𝒟.cdisk x 1) (e : F.𝔡.E) : fderiv ℝ (fun v => (F.𝔡.j v).J p) o₀.1.2 e = 0 := by
  have h1 : ∀ᶠ v in 𝓝 o₀.1.2, ((o₀.1.1, v) : F.Param) ∈ F.O := (Continuous.prodMk_right o₀.1.1).continuousAt.eventually (F.isOpen_O.mem_nhds o₀.2)
  have h2 : (fun v => (F.𝔡.j v).J p) =ᶠ[𝓝 o₀.1.2] fun _ => α.X.j.J p := h1.mono fun v hv => F.agreesOn ⟨_, hv⟩ x p hp
  rw [h2.fderiv_eq, fderiv_const_apply]; rfl

/-- **The variation of a glued surface**, multiplied by `κ`, is on the necks the form of a twist and off the necks the form of the deformation. -/
theorem isGluedForm_neckVar (o₀ : F.O) (hF : IsUniformizing .exponential F) (hc : ∀ x, (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0) (κ : ℂ) (w : F.Npar o₀ × F.𝔡.E) {A₀ : Omega01 (frozenBase (short_exponential F) o₀).k₀}
    (hA₀ : ∀ p, A₀.val p = fderiv ℝ (fun v => (F.𝔡.j v).J p) o₀.1.2 w.2) :
    IsGluedForm (frozenBase (short_exponential F) o₀) (fun x => 2 * Complex.I * κ * (-2 * Real.pi * w.1.1 (nodeOf x))) (κ • (neckVar o₀ hF).A w) (κ • A₀) := by
  have hs := short_exponential F
  let τ : F.Npar o₀ × F.𝔡.E → GluePar (frozenBase hs o₀).𝒟 := fun w => F.gpar .exponential (neckO o₀ w)
  have h0 : τ 0 = (⟨(frozenBase hs o₀).k₀, (frozenBase hs o₀).agrees⟩, (frozenBase hs o₀).c₀) := by
    change F.gpar .exponential (neckO o₀ 0) = _
    rw [neckO_zero]; rfl
  obtain ⟨h1, h2⟩ := smooth_gpar hs (contDiffAt_neckO o₀)
  refine ⟨fun x p hp hx φ hφ hφp hφq v => ?_, fun p hp hf v => ?_, fun x p hx => ?_⟩
  · let L' : F.Npar o₀ × F.𝔡.E →L[ℝ] ℂ := (((-2 * Real.pi : ℂ) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α.X.nodes => ℂ) (nodeOf x)).comp (F.Npar o₀).subtypeL)).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
    have hL : HasFDerivAt (fun w => Complex.log ((τ w).2.1 (nodeOf x) / (frozenBase hs o₀).c₀.at' x)) L' 0 := L'.hasFDerivAt.congr_of_eventuallyEq (eventually_log o₀ x (hc x))
    have key := fderiv_K_neck (frozenTwist hs o₀) h0 h1 h2 (δ := w) hp (hc x) hx hφ hφp hφq hL v
    have e1 : dc φ ((frozenBase hs o₀).q p) ((κ • (neckVar o₀ hF).A w).val ((frozenBase hs o₀).q p) v) = κ * dc φ ((frozenBase hs o₀).q p) (((neckVar o₀ hF).A w).val ((frozenBase hs o₀).q p) v) := by
      have e2 := hφ.holo _ hφp (((neckVar o₀ hF).A w).val ((frozenBase hs o₀).q p) v)
      change dc φ _ _ = Complex.I * dc φ _ _ at e2
      rw [Omega01.smul_apply, map_add, map_smul, map_smul, e2, Complex.real_smul, Complex.real_smul]
      conv_rhs => rw [← Complex.re_add_im κ]
      ring
    have e3 : dc φ ((frozenBase hs o₀).q p) (((neckVar o₀ hF).A w).val ((frozenBase hs o₀).q p) v) = _ := (congrArg (fun T : E2 →L[ℝ] E2 => dc φ ((frozenBase hs o₀).q p) (T v)) (neckVar_val o₀ hF w _)).trans key
    have e4 : ∀ s, twistFieldDeriv ‖(frozenBase hs o₀).c₀.at' x‖ ((frozenBase hs o₀).𝒟.chart x p) (2 * Complex.I * κ * (-2 * Real.pi * w.1.1 (nodeOf x))) s = 2 * Complex.I * κ * twistFieldDeriv ‖(frozenBase hs o₀).c₀.at' x‖ ((frozenBase hs o₀).𝒟.chart x p) (L' w) s := fun s => by
      change _ * _ = 2 * Complex.I * κ * (((-2 * Real.pi : ℂ) * w.1.1 (nodeOf x)) * _)
      ring
    rw [e1, e3, e4, e4]
    change 2 * Complex.I * (κ * (Complex.I * twistFieldDeriv _ _ _ (dc φ _ v) - twistFieldDeriv _ _ _ (Complex.I * dc φ _ v))) = _
    ring
  · -- off the necks
    let B := frozenBase hs o₀
    let T := frozenTwist hs o₀
    let R : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p)
    have hsec : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p) R := ((contMDiffAt_sec hp).mdifferentiableAt (by simp)).hasMFDerivAt
    have hV : (τ 0).2.1 ∈ T.V := by rw [h0]; exact T.mem
    have hfree : B.Free p := fun x _ => hf x
    have h3 : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ v, R ((neckJ o₀ w).J (B.q p) v) = (F.𝔡.j (o₀.1.2 + w.2)).J p (R v) := by
      filter_upwards [h2.continuousAt.eventually (T.isOpen.mem_nhds hV), eventually_neckO o₀] with w hw hw'
      have h4 : Intertwines (K T (τ w)) (τ w).1.1 (B.sec hp) (B.q p) := by
        refine ((eventually_intertwines_sec T hp).self_of_nhds (τ w) hw).congr ?_
        filter_upwards [(contMDiffAt_sec hp).continuousAt.eventually (by rw [sec_q]; exact B.isOpen_free.mem_nhds hfree)] with y hy using (T.off _ _ hy).symm
      obtain ⟨R', a1, a2⟩ := h4
      obtain rfl : R' = R := hasMFDerivAt_unique a1 hsec
      intro v
      refine (a2 v).trans ?_
      rw [sec_q]
      change (F.𝔡.j (neckO o₀ w).1.2).J p _ = _
      rw [hw']; rfl
    have h5 : R (((neckVar o₀ hF).A w).val (B.q p) v) = A₀.val p (R v) := by
      rw [neckVar_val, hA₀]
      have a1 : HasFDerivAt (fun w => (neckJ o₀ w).J (B.q p)) (fderiv ℝ (fun w => (neckJ o₀ w).J (B.q p)) 0) 0 := ((SmoothFamilyAt.contDiffAt (smoothJ_neckJ o₀) (B.q p)).differentiableAt (by simp)).hasFDerivAt
      have a2 : HasFDerivAt (fun w : F.Npar o₀ × F.𝔡.E => o₀.1.2 + w.2) (ContinuousLinearMap.snd ℝ (F.Npar o₀) F.𝔡.E) 0 := hasFDerivAt_snd.const_add _
      have a3 : HasFDerivAt (fun v => (F.𝔡.j v).J p) (fderiv ℝ (fun v => (F.𝔡.j v).J p) o₀.1.2) (o₀.1.2 + (0 : F.Npar o₀ × F.𝔡.E).2) := by
        rw [show o₀.1.2 + (0 : F.Npar o₀ × F.𝔡.E).2 = o₀.1.2 from add_zero _]; exact (differentiableAt_defo o₀ p).hasFDerivAt
      have a4 := (HasFDerivAt.comp (0 : F.Npar o₀ × F.𝔡.E) (g := fun v => (F.𝔡.j v).J p) (f := fun w : F.Npar o₀ × F.𝔡.E => o₀.1.2 + w.2) a3 a2).clm_apply (hasFDerivAt_const (R v) 0)
      have a5 := R.hasFDerivAt.comp (0 : F.Npar o₀ × F.𝔡.E) (a1.clm_apply (hasFDerivAt_const v 0))
      have a6 := congrArg (fun S : F.Npar o₀ × F.𝔡.E →L[ℝ] E2 => S w) (a5.unique (a4.congr_of_eventuallyEq (h3.mono fun w hw => hw v)))
      simpa using a6
    obtain ⟨R', b1, b2⟩ := intertwines_sec_base hp
    obtain rfl : R' = R := hasMFDerivAt_unique b1 hsec
    change R ((κ • (neckVar o₀ hF).A w).val (B.q p) v) = (κ • A₀).val p (R v)
    rw [Omega01.smul_apply, Omega01.smul_apply, map_add, map_smul, map_smul, b2, h5, sec_q]
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [Omega01.smul_apply, hA₀, fderiv_defo_disc o₀ (disk_subset_cdisk _ _ (inner_cdisk_subset (l := twoScale) x hx))]
    simp

/-! ## 3. The estimate -/

/-- **The estimate for the glued surfaces of a family.** `𝒱` is the variation of the closed surface, for the points `Z`; `U` is a vector field on the glued surface `α_{o₀}` with `∂̄U = κ A'`, `A'` the variation of `α_{o₀}` in the direction `w`; `τ` is a holomorphic field on the closed surface which has the values of `U` at the points of `Z` off the discs, and is `0` at the points of `Z` which are nodal points. -/
theorem exists_family_bound (hF : IsUniformizing .exponential F) {Z : Set α.X.S} (𝒱 : DomainVar α.X.j Z F.𝔡.E) (h𝒱 : ∀ v p, (𝒱.A v).val p = fderiv ℝ (fun w => (F.𝔡.j w).J p) 0 v) (𝒜 : DiscAtlas α.X.j Z) (hol : holFields α.X.j Z = ⊥) {κ : ℂ} (hκ : κ ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (o₀ : F.O), 0 ≤ ε → ε ≤ 1 / 64 → C * ε ≤ 1 / 2 → o₀.1.2 = 0 → (∀ x, (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0 ∧ ‖(frozenBase (short_exponential F) o₀).c₀.at' x‖ ≤ ε) →
      ∀ (w : F.Npar o₀ × F.𝔡.E) (U : (F.surf .exponential o₀).X.S → E2) (τ : α.X.S → E2) (b : ℝ), SmoothVectorField U → IsDbar (F.surf .exponential o₀).X.j U (κ • (neckVar o₀ hF).A w).val →
      SmoothVectorField τ → IsDbar α.X.j τ (0 : Omega01 α.X.j).val → 0 ≤ b → 𝒜.BddV τ b →
      (∀ p ∈ Z, (τ p = 0 ∧ p ∈ nodalPts α.X) ∨ (pullF (frozenBase (short_exponential F) o₀) U p = τ p ∧ ∀ x, p ∉ F.𝒟.cdisk x 1)) →
      (∃ W : α.X.S → E2, (∀ p, (∀ x, p ∉ F.𝒟.cdisk x 1) → W p = pullF (frozenBase (short_exponential F) o₀) U p) ∧ 𝒜.BddV (fun x => W x - τ x) (C * ε * b)) ∧ ‖w.2‖ ≤ C * ε * b := by
  have hs := short_exponential F
  let χ : nodalPts α.X → OpenPartialHomeomorph α.X.S ℂ := (inner F.𝒟 twoScale).chart
  have hχ : ∀ x, HolChart α.X.j (χ x) := fun x => ⟨((inner F.𝒟 twoScale).hol x).smooth, ((inner F.𝒟 twoScale).hol x).smooth_symm, ((inner F.𝒟 twoScale).hol x).holo⟩
  obtain ⟨C, hC, h⟩ := (𝒱.cmul hκ).exists_neck_bound 𝒜 hol hχ (fun x => (inner F.𝒟 twoScale).target x) fun x x' p a1 a2 a3 a4 => eq_of_mem (𝒟 := inner F.𝒟 twoScale) ⟨a1, a2⟩ ⟨a3, a4⟩
  refine ⟨C, hC, fun ε o₀ hε hε1 hCε ho hc w U τ b hU hd hτ hτ0 hb hbτ hZ => ?_⟩
  have hsub : ∀ {p : α.X.S}, (∀ x, p ∉ F.𝒟.cdisk x 1) → ∀ x, p ∉ (inner F.𝒟 twoScale).cdisk x 1 := fun hp x hx => hp x (disk_subset_cdisk _ _ (inner_cdisk_subset (l := twoScale) x hx))
  have ek : α.X.j = (frozenBase hs o₀).k₀ := by
    change α.X.j = F.𝔡.j o₀.1.2
    rw [ho, F.𝔡.j_zero]
  -- the form of the deformation, for the structure of the base
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Omega01 (frozenBase hs o₀).k₀, ∀ p, A₀.val p = (𝒱.A w.2).val p := by
    generalize 𝒱.A w.2 = A
    revert A; rw [ek]; exact fun A => ⟨A, fun _ => rfl⟩
  have hG := isGluedForm_neckVar o₀ hF (fun x => (hc x).1) κ w (A₀ := A₀) fun p => by rw [hA₀, h𝒱, ho]
  have hhalf : ∀ x, ‖(frozenBase hs o₀).c₀.at' x‖ ≤ 1 / 2 := fun x => ((hc x).2.trans hε1).trans (by norm_num)
  have hN := NeckField.cast ek.symm (A' := (𝒱.cmul hκ).A w.2) (fun p => ContinuousLinearMap.ext fun v => by
    change (κ • A₀).val p v = (κ • 𝒱.A w.2).val p v
    rw [Omega01.smul_apply, Omega01.smul_apply, hA₀, ← ek]) (neckField_isNeckField hG (fun x => (hc x).1) hhalf hU hd)
  set ℓ : nodalPts α.X → ℂ := fun x => 2 * Complex.I * κ * (-2 * Real.pi * w.1.1 (nodeOf x)) with hℓ
  have hℓp : ∀ x, ℓ (partner x) = ℓ x := fun x => by rw [hℓ]; simp only [nodeOf_partner]
  have res := h ε (fun x => (frozenBase hs o₀).c₀.at' x) partner (neckRead (frozenBase hs o₀) U ℓ) (neckField (frozenBase hs o₀) U ℓ) w.2 τ b hε hε1 hCε hc hN
    (fun x z a1 a2 => differentiableAt_neckRead hG (fun x => (hc x).1) hU hd x a1 a2.le) (fun x => (frozenBase hs o₀).c₀.at_partner x)
    (fun x => ⟨ℓ x, fun z a1 a2 => neckRead_partner (fun x => (hc x).1) hℓp x a1 a2⟩) hτ hτ0 hb hbτ fun p hp => ?_
  · refine ⟨⟨_, fun p hp => ?_, res.1⟩, res.2⟩
    rw [fillField_off fun x hx => ?_, neckField_off (hsub hp)]
    by_contra h'
    exact hsub hp x ⟨hx, (not_lt.1 h').trans (by norm_num)⟩
  · rcases hZ p hp with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨a1, ⟨p, a2⟩, (inner F.𝒟 twoScale).mem ⟨p, a2⟩, (inner F.𝒟 twoScale).zero ⟨p, a2⟩⟩
    · refine Or.inr ⟨(neckField_off (hsub a2)).trans a1, fun x hx => ?_⟩
      by_contra h'
      exact hsub a2 x ⟨hx, (not_lt.1 h').trans (by norm_num)⟩

end SFT
