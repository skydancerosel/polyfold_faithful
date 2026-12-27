import SFT.Orientation.FillLift
import SFT.Orientation.NeckRead
import SFT.Orientation.NeckLoopEq
import SFT.Building.FilledFredholmAll

/-!
# The data on the necks of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5 (for the nodes).

* `rayP X j`: the parameters of the neck `j` with a positive gluing parameter: `r > 0` at an interface pair, `a > 0` real at a node. For them the rotation of the gluing is the one of the building.
* `NeckChoice C f j`: the data on the neck `j`: the coefficients of the filled operator, the trivialization, the gluing family, the estimate of the filled section, a frame at the two points of the neck, and the reading of the loops of the coefficients in this frame.
* **`exists_neckChoice`**: they exist on every neck, for every filled section which is read as the filled operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient IsSymm IsLoopSmooth kerLoops SumV sumCS SmLoop sumSmLoop OrbitChart k_ne_zero)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT SFT.Orientation BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Glue
open SFT.Orbit (vecE)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-- **The parameters with a positive gluing parameter.** -/
def rayP (X : ChartData δ) : ∀ j, Set (VP X j)
  | .inl _ => {b : ℝ × ℝ × ℝ | 0 < b.1}
  | .inr _ => {a : ℂ | 0 < a.re ∧ a.im = 0}

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

variable (X) in
/-- **The gluing parameter of the neck `j`** at the parameters `(r, c^x, c^y)`, `a`, for the angles of the building. -/
def glP : ∀ j, VP X j → ℂ
  | .inl z, b => coreGl (perOf X.B z.1.1) (cenPar ((ZSp.par X.v₀).1 z) (orbGl b))
  | .inr _, a => a

/-- **The data on the neck `j`.** -/
structure NeckChoice (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (j : Pr X.B) where
  /-- the parameters of the coefficients -/
  P : Type
  [grpP : NormedAddCommGroup P]
  [modP : NormedSpace ℝ P]
  [finP : FiniteDimensional ℝ P]
  /-- the indices of the kernel -/
  κ : Type
  [finκ : Fintype κ]
  [decκ : DecidableEq κ]
  /-- the coefficients of the splicing and of the filler -/
  N : NeckData P (Option (Fin (finrank ℝ E))) κ
  /-- the coefficients of the Cauchy–Riemann operator at the two ends -/
  Dx : SFT.Orbit.CRData P (Fin (finrank ℝ E))
  Dy : SFT.Orbit.CRData P (Fin (finrank ℝ E))
  /-- the speed of the cylinder -/
  τ : ℝ
  cr : IsCRNeck N Dx Dy τ
  coef : IsNeckCoef N Dx
  /-- the parameters of the coefficients as functions of the gluing parameters -/
  α : VP X j →L[ℝ] P
  zero_mem : (0 : P) ∈ N.D ∩ N.C
  a_zero : N.a 0 = 0
  gl : ∀ b, N.a (α b) = glP X j b
  /-- the trivialization of the neck -/
  𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))
  /-- the reading of the building -/
  h₀ : (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0
  hh : ∀ m, h₀ ∈ range ((pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))).toBase m)
  glue : GluingFamily 𝒯 (cP X j) fun b => linGlued N Dx Dy (ℓ := 2) le_rfl (wtP X j) (wtP_pos X j) (wtP_mono X j) X.hβ hh (α b)
  matched : Matched C j 𝒯
  est : NeckData₁ C f j 𝒯 (fun b => linGlued N Dx Dy (ℓ := 2) le_rfl (wtP X j) (wtP_pos X j) (wtP_mono X j) X.hβ hh (α b)) fun m => (hh m).choose
  /-- frames at the two points of the neck -/
  T : PairFrameAt 𝒜 h j
  /-- the reading of the loops of the coefficients in the frames -/
  𝔏 : LoopReading N 0 (sumCS (stdCS (n - 1))) T.S (-T.ϑ₁)
  lim : ReadLim 𝒯 T 𝔏.F
  ray : ∀ᶠ b in 𝓝 (0 : VP X j), b ∈ rayP X j → α b ∈ N.D ∩ N.C ∧ N.a (α b) ≠ 0 ∧ (∀ i k t, N.Xx.B i k (α b, t) = N.Xx.B i k (0, t)) ∧ (∀ i k t, N.Yx.B i k (α b, t) = N.Yx.B i k (0, t)) ∧ ∃ k : ℤ, glTwist (N.a (α b)) = T.ϑ₁ + T.ϑ₂ + k

attribute [instance] NeckChoice.grpP NeckChoice.modP NeckChoice.finP NeckChoice.finκ NeckChoice.decκ

/-- The rotation of a positive real gluing parameter is an integer. -/
theorem glTwist_ray {a : ℂ} (h0 : 0 < a.re) (h1 : a.im = 0) : ∃ k : ℤ, glTwist a = 0 + 0 + k := by
  have e : a = ((a.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h1, Complex.ofReal_im])
  refine ⟨0, ?_⟩
  rw [e, glTwist, Complex.arg_ofReal_of_nonneg h0.le]
  simp

/-- **The frame at a node, read in the chart, is an isomorphism.** -/
theorem injective_nodeRead (e : FloorNode X.B) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V →L[ℝ] ℝ × (Fin X.N → ℝ)} (hg : ∀ v, 𝒜.aP (emC X.L (X.B.u (nodeL e))) (g v) = g v) (hi : Injective g) :
    Injective (nodeRead C e g) := by
  have hK : X.B.u (nodeL e) ∈ C.Λ.K (.inr e) := C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e))
  refine (injective_iff_map_eq_zero _).2 fun v hv => hi ?_
  rw [map_zero]
  obtain ⟨a, ξ, h1⟩ := 𝒜.exists_tv (q := X.B.u (nodeL e)) (g v)
  rw [hg] at h1
  have h2 : SFT.idProd (C.Λ.Θ (.inr e) (emC X.L (X.B.u (nodeL e)))) (g v) = 0 := hv
  rw [h1, SFT.idProd_apply] at h2
  have h3 := C.Λ.Θ'_chartD (.inr e) _ hK ξ
  have h4 : chartD E (C.Λ.ch (.inr e)) (X.B.u (nodeL e)) ξ = 0 := (C.Λ.Θ_tan _ _ hK ξ).symm.trans (congrArg Prod.snd h2)
  rw [h4, map_zero] at h3
  rw [h1]
  have h5 : a = 0 := congrArg Prod.fst h2
  exact Prod.ext h5 h3.symm

variable {C} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The reading of the loops at an orbit**, for a chart around the representative `γ` of the orbit. -/
theorem exists_loopReading_rep {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {ψ : SpecialCoord J (stdCS (n - 1))} (hF : ψ.IsFor P) (hnd : P.IsNondegenerate H) {γ : S¹ → Q} (hγ : IsEmbeddedLoop E γ) (hψ : ψ.loop = γ) {ι : Type} [Fintype ι] [DecidableEq ι] (c : OrbitChart E γ ι)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (p₀ : Par4) {S : SmLoop (SumV (GWMemoir.StdE (n - 1)))} {ϑ : ℝ} (hS : S = sumSmLoop (orbS hP hF)) (hϑ : ϑ = p₀.2.2.1 / P.k) :
    ∃ c' : OrbitChart E ψ.loop ι, c'.Φ = c.Φ ∧ ∃ 𝔏 : LoopReading (c.neck hγ hA (k_ne_zero P) P.T p₀) 0 (sumCS (stdCS (n - 1))) S ϑ, 𝔏.F.G = c'.frameK P := by
  subst hψ
  have e : ϑ = SFT.Filler.phX p₀ (0 : ℝ × Par4) / P.k := by rw [hϑ, SFT.Filler.phX, Prod.snd_zero, add_zero]
  subst e
  subst hS
  obtain ⟨G, hG⟩ := Fredholm.exists_frame (G := c.frameK P) (c.contDiff_frameK (P := P)) (c.frameK_add_one (P := P)) (c.injective_frameK (P := P))
  obtain ⟨𝔏, h𝔏⟩ := exists_loopReading_orbit hP hF hnd c hγ hA hE hG (k_ne_zero P) P.T p₀ 0
  rw [← orbLoop_eq hP hF]
  exact ⟨c, rfl, 𝔏, by rw [h𝔏]; exact hG⟩

/-- **The parameters with `r > 0` at an orbit**: the gluing parameter is `≠ 0`, the loops of the kernel are those at `0`, and the rotation is the angle of the building. -/
theorem neck_ray {γ : S¹ → Q} {ι : Type} [Fintype ι] [DecidableEq ι] (c : OrbitChart E γ ι) (hγ : IsEmbeddedLoop E γ) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) {k : ℕ} {hk : k ≠ 0} {T : ℝ} (hT : 0 < T) (p₀ : Par4) :
    ∀ᶠ b in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < b.1 → orbGl b ∈ (c.neck hγ hA hk T p₀).D ∩ (c.neck hγ hA hk T p₀).C ∧ (c.neck hγ hA hk T p₀).a (orbGl b) ≠ 0 ∧
      (∀ i j t, (c.neck hγ hA hk T p₀).Xx.B i j (orbGl b, t) = (c.neck hγ hA hk T p₀).Xx.B i j (0, t)) ∧ (∀ i j t, (c.neck hγ hA hk T p₀).Yx.B i j (orbGl b, t) = (c.neck hγ hA hk T p₀).Yx.B i j (0, t)) ∧
      ∃ m : ℤ, glTwist ((c.neck hγ hA hk T p₀).a (orbGl b)) = p₀.2.2.2 + m := by
  have hD : ∀ᶠ b : ℝ × ℝ × ℝ in 𝓝 0, orbGl b ∈ (c.neck hγ hA hk T p₀).D :=
    (orbGl.continuous.tendsto 0).eventually ((c.neck hγ hA hk T p₀).isOpen_D.mem_nhds (by rw [map_zero]; exact (SFT.Fredholm.zero_mem_neck c hγ hA hk hT p₀).1))
  filter_upwards [hD] with b hb hr0
  have hb1 : (b.1, (p₀ + (orbGl b).2).2.1 - (p₀ + (orbGl b).2).1) ∈ rhoDomain T := hb.1
  refine ⟨⟨hb, hr0.le⟩, fun h0 => ?_, fun i j t => ?_, fun i j t => ?_, ?_⟩
  · have h6 := norm_orbitGluing hr0.le hb1 (p₀ + (orbGl b).2).2.2.2
    have h7 := orbitRho_pos hr0 hb1
    have h8 : orbitGluing T b.1 ((p₀ + (orbGl b).2).2.1 - (p₀ + (orbGl b).2).1) (p₀ + (orbGl b).2).2.2.2 = 0 := h0
    rw [h8, norm_zero] at h6
    exact h7.ne h6
  · exact congrArg (fun μ : ℝ => (c.loops hγ hA k).X i j (((k : ℤ) : ℝ) * t + μ)) (phX_orbGl p₀ b)
  · exact congrArg (fun μ : ℝ => (c.loops hγ hA k).Y i j (((k : ℤ) : ℝ) * t + μ)) (phX_orbGl p₀ b)
  · obtain ⟨m, hm⟩ := glTwist_orbitGluing hr0 hb1 (p₀ + (orbGl b).2).2.2.2
    refine ⟨m, hm.trans ?_⟩
    rw [orbGl_apply]
    change p₀.2.2.2 + 0 + (m : ℝ) = _
    rw [add_zero]

set_option maxHeartbeats 1000000 in
/-- The data on a pair of an interface. -/
theorem exists_neckChoice_iface (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsReadSection Fc D f W s₂) (z : IfacePair X.B) : Nonempty (NeckChoice C f (.inl z)) := by
  classical
  obtain ⟨P, γ, c, A, hA, h1, h2, h3, h4, h5, hread⟩ := hf.iface z
  obtain ⟨𝒯, h₀, hh, hG, hM, S, hS, hn⟩ := exists_ifaceTriv C hB z hA h1 h2 h3 h4 h5
  obtain ⟨ψ, hψ⟩ := lemma_18_13_std (J := J) P.2 γ h2
  have hF : ψ.IsFor P.1 := ⟨γ, h2, hψ⟩
  obtain ⟨T, t1, t2, t3, t4, -⟩ := exists_pairFrame_fit 𝒜 h hB z h1 h3 hψ hF
  have hnd : P.1.IsNondegenerate H := by
    obtain ⟨𝒪, ⟨-, -, eP, -⟩, -⟩ := exists_orbitData_fit hB z h1 h3 hψ
    have := IsAdmissibleWeight.isNondegenerate (𝒪.end_ ⟨z.1.1, (iface_punct z).1⟩).reeb ((𝒪.end_ ⟨z.1.1, (iface_punct z).1⟩).adm 0)
    rwa [eP] at this
  set p₀ : Par4 := (ZSp.par X.v₀).1 z with hp₀
  obtain ⟨c', hc', 𝔏, hL⟩ := exists_loopReading_rep P.2 hF hnd γ.2 hψ c hA h5 p₀ (ϑ := -T.ϑ₁) t3 (by rw [t1, neg_neg])
  have hz := SFT.Fredholm.zero_mem_neck c γ.2 hA (k_ne_zero P.1) P.1.T_pos p₀
  exact ⟨{
    P := ℝ × Par4
    κ := Fin 2
    N := c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀
    Dx := c.dataAt γ.2 hA P.1.k (contDiff_phX p₀)
    Dy := c.dataAt γ.2 hA P.1.k (contDiff_phY P.1.k p₀)
    τ := P.1.T
    cr := isCRNeck_orbit P.2 h2 c hA h5 p₀
    coef := isNeckCoef_orbit c γ.2 hA (k_ne_zero P.1) P.1.T p₀
    α := orbGl
    zero_mem := hz
    a_zero := coreGl_zero P.1.T (p₀ + 0)
    gl := fun b => by
      have hT : perOf X.B z.1.1 = P.1.T := by rw [perOf, h1]; rfl
      exact (congrArg (fun T => coreGl T (cenPar p₀ (orbGl b))) hT).symm
    𝒯 := 𝒯
    h₀ := h₀
    hh := hh
    glue := hG
    matched := hM
    est := by
      intro 𝒯' L e1 e2 hMa M χ hχ hR x₀ hx₀ Φ hΦ hp hv
      obtain ⟨S₁, hx₀⟩ := hx₀
      obtain ⟨R, hR⟩ := hR
      refine neckEstimate_iface C M hχ x₀ hf hΦ hp hv hMa z hA hread (e1 ▸ e2 ▸ hG) (α := fun a => a) (fun _ => rfl) (k₀ := fun m => (hh m).choose) (e2 ▸ ?_) (S₁ := max S S₁) (fun m => ?_) fun m => (hx₀ m).mono' (le_max_right _ _)
      · exact IsNeckSection.orbit P.2 h2 c hA h5 _ hh (hχ (.inl z)).prof hR
      · exact (NearAt.of_eq (hh m).choose_spec).trans' (hn.mono' (le_max_left _ _))
    T := T
    𝔏 := 𝔏
    lim := readLim_orbit C hB z h1 hF hψ h3 hM c' (h4.trans hc'.symm) T t1 t2 t4 hL
    ray := (neck_ray c γ.2 hA P.1.T_pos p₀).mono fun b hb hr => by
      obtain ⟨a1, a2, a3, a4, k, a5⟩ := hb hr
      refine ⟨a1, a2, a3, a4, k, a5.trans ?_⟩
      rw [t1, t2]; ring }⟩

set_option maxHeartbeats 1000000 in
/-- The data on a nodal pair. -/
theorem exists_neckChoice_node (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsReadSection Fc D f W s₂) (e : FloorNode X.B) : Nonempty (NeckChoice C f (.inr e)) := by
  classical
  obtain ⟨A, hA, hc, hA0, hread⟩ := hf.node e
  have hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4 := fun p hp => mem_ball_zero_iff.1 hp
  obtain ⟨𝒯, h₀, hh, hG, hM, S, hS, hn⟩ := exists_nodeTriv C hB e hA hc hA0 hg4
  obtain ⟨g, l, Fr⟩ := exists_constFrame 𝒜 (X.B.u (nodeL e))
  obtain ⟨T, t1, t2, t3, t4, -⟩ := exists_pairFrame_fit_node 𝒜 h hB e Fr
  have hi : Injective g := LeftInverse.injective (g := l) (Fr.inv 0)
  have hP : ∀ v, 𝒜.aP (emC X.L (X.B.u (nodeL e))) (g v) = g v := fun v => by rw [← Fr.proj 0, Fr.inv 0]
  have hdim : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = finrank ℝ (SFT.Orbit.Tgt (Fin (finrank ℝ E))) := by
    rw [finrank_eq_of_neckTriv 𝒯 T, finrank_prod, finrank_self, finrank_fintype_fun_eq_card, Fintype.card_option, add_comm]
  let G : SumV (GWMemoir.StdE (n - 1)) ≃L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E)) :=
    (LinearMap.linearEquivOfInjective (nodeRead C e g : _ →ₗ[ℝ] _) (injective_nodeRead C e hP hi) hdim).toContinuousLinearEquiv
  have hb := contDiff_const (𝕜 := ℝ) (n := ∞) (E := ℂ) (c := C.κ (nodeL e) (X.B.u (nodeL e)))
  have key : ∃ 𝔏 : LoopReading (Node.neck hA hb isOpen_ball contDiffOn_id hg4) 0 (sumCS (stdCS (n - 1))) T.S (-T.ϑ₁), ∀ t v, vecE (Fin (finrank ℝ E)) (𝔏.F.G t v) = nodeRead C e g v := by
    rw [t3]
    exact exists_loopReading_const hA hb isOpen_ball contDiffOn_id hg4 0 (sumCS (stdCS (n - 1))) G (-T.ϑ₁)
  obtain ⟨𝔏, hL⟩ := key
  exact ⟨{
    P := ℂ
    κ := Option (Fin (finrank ℝ E))
    N := Node.neck hA hb isOpen_ball contDiffOn_id hg4
    Dx := Node.crData hA hb
    Dy := Node.crData hA hb
    τ := 0
    cr := isCRNeck_node hA hb isOpen_ball contDiffOn_id hg4
    coef := isNeckCoef_node hA hb isOpen_ball contDiffOn_id hg4
    α := ContinuousLinearMap.id ℝ ℂ
    zero_mem := ⟨mem_ball_self (by norm_num), mem_univ _⟩
    a_zero := rfl
    gl := fun _ => rfl
    𝒯 := 𝒯
    h₀ := h₀
    hh := hh
    glue := hG
    matched := hM
    est := by
      intro 𝒯' L e1 e2 hMa M χ hχ hR x₀ hx₀ Φ hΦ hp hv
      refine neckEstimate_node C M hχ x₀ hf hΦ hv hMa e hA hread (e1 ▸ e2 ▸ hG) (α := fun a => a) (fun _ => rfl) (k₀ := fun m => (hh m).choose) (e2 ▸ ?_) (S₁ := S) fun m => ?_
      · have hK : X.B.u (nodeL e) ∈ C.Λ.K (.inr e) := C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e))
        have e0 : C.κ (nodeL e) = C.Λ.ch (.inr e) := C.Λ.ch_eq (.inr e, false)
        exact IsNeckSection.node hA (e0 ▸ C.Λ.diffeo (.inr e)) (by rw [e0]; exact C.Λ.source _ hK) (hc.mono fun q hq => hq 0) hg4 hh
      · exact (NearAt.of_eq (hh m).choose_spec).trans' hn
    T := T
    𝔏 := 𝔏
    lim := readLim_node C hB e hM T t4 hL
    ray := by
      have h1 : ∀ᶠ b : ℂ in 𝓝 0, b ∈ ball (0 : ℂ) (1 / 4) := ball_mem_nhds _ (by norm_num)
      filter_upwards [h1] with b hb hr
      refine ⟨⟨hb, mem_univ _⟩, fun h0 => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
      · have h3 : b = 0 := h0
        have h4 : (0 : ℝ) < b.re := hr.1
        rw [h3] at h4
        exact lt_irrefl _ h4
      · rw [t1, t2]; exact glTwist_ray hr.1 hr.2 }⟩

/-- **The data exist on every neck.** -/
theorem exists_neckChoice (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsReadSection Fc D f W s₂) (j : Pr X.B) : Nonempty (NeckChoice C f j) := match j with
  | .inl z => exists_neckChoice_iface hB hf z
  | .inr e => exists_neckChoice_node hB hf e

end SFT.Filler
