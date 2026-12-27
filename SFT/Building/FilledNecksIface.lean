import SFT.Building.FilledNecksNode

/-!
# The necks at the interface pairs, for the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

* `NearAt.pairShear`: the shears of the half cylinders keep `s`, so elements with the same values near the ends have sheared elements with this property.
* **`exists_endSec`**: a section `x₀`, in all levels, with given readings near the ends of all necks.
* `rd_ptN_iface`: the reading of the point with the variables `(b, (c, x))` at an interface pair: the parameters are `p₀ + (c^x, c^y, m, ϑ)`, and near the ends the values are those of `Sh_ϑ(k₀ + ρ x)`.
* **`neckEstimate_iface`**: the estimate on the neck of an interface pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

/-! ## 1. Shears near the ends -/

/-- **The shears keep the property to have the same values near the ends.** -/
theorem NearAt.pairShear {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} (hk : 2 ≤ ℓ + m) {S : ℝ} (hS : 0 ≤ S) {χ : ℝ → ℝ} (hχ : IsShearProfile χ) (θ : ℝ) {x x' : (pairSc ℓ d h0 hmono (Option ι)) m} (h : NearAt S x x') :
    NearAt S (Fredholm.pairShear ℓ d h0 hmono (Option ι) χ θ m x) (Fredholm.pairShear ℓ d h0 hmono (Option ι) χ θ m x') := by
  obtain ⟨f, hf⟩ := exists_isRep_one hk x
  obtain ⟨f', hf'⟩ := exists_isRep_one hk x'
  obtain ⟨g, hg, h1⟩ := isRep_pairShear hχ hf θ
  obtain ⟨g', hg', h1'⟩ := isRep_pairShear hχ hf' θ
  refine nearAt_of_rep hS hg hg' fun b y hy => ?_
  have hy0 : 0 < y.1 := hS.trans_lt hy
  cases b
  · rw [(h1 y hy0).2, (h1' y hy0).2]; exact h.eq_rep hS hf hf' false (y := (y.1, _)) hy
  · rw [(h1 y hy0).1, (h1' y hy0).1]; exact h.eq_rep hS hf hf' true hy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)
  {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (x₀ : ∀ m, secF 𝒜 h m)
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-- The pair space of the pair `j`, for the sections. -/
abbrev pS (X : ChartData δ) (j : Pr X.B) : ScBanach := pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))

/-! ## 2. A section with given readings near the ends -/

/-- **A section, in all levels, with given readings near the ends of all necks.** -/
theorem exists_endSec {k₀ : ∀ j m, (pS X j) m} {h₀ : ∀ j, (pS X j) 0} (hk : ∀ j m, (pS X j).toBase m (k₀ j m) = h₀ j) :
    ∃ x₀ : ∀ m, secF 𝒜 h m, (∀ m, (sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (x₀ m) = x₀ 0) ∧ ∀ j m, NearAt ((𝒯 j).s₀ + 2) (rhoN M j m (x₀ m)) (k₀ j m) := by
  let η : ∀ j m, (pS X j) m →L[ℝ] secF 𝒜 h m := fun j m => (M j).η m
  have hd := ((pairSystem (h := h) 𝒯).necks M (P := fun _ => Unit) fun _ _ => ScOperator.zeroOp _ _).disj
  refine ⟨fun m => ∑ j, η j m (k₀ j m), fun m => ?_, fun j m => ?_⟩
  · refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine ((M j).η.toBase_comm m _).trans (congrArg (η j 0) ((hk j m).trans ((hk j 0).symm.trans ?_)))
    rfl
  · have h1 : rhoN M j m (∑ i, η i m (k₀ i m)) = rhoN M j m (η j m (k₀ j m)) :=
      (map_sum (rhoN M j m) _ _).trans (Finset.sum_eq_single j (fun i _ hi => hd j i hi.symm m (k₀ i m)) (by simp))
    have hs : 0 ≤ (𝒯 j).s₀ + 2 := by linarith [(𝒯 j).one_le]
    obtain ⟨g, hg⟩ := exists_isRep_one (show 2 ≤ 3 + m by omega) (k₀ j m)
    refine (NearAt.of_eq h1).trans' (nearAt_of_rep hs (NeckSystem.isMulOp_ρη (M j) m (by omega) _ _ hg) hg fun b y hy => ?_)
    have h2 : (𝒯 j).κ y.1 = 1 := (𝒯 j).κ_one hy.le
    exact (congrArg (fun r : ℝ => (r * r) • g b y) h2).trans (by rw [one_mul, one_smul])

/-! ## 3. The reading of the point -/

/-- Points of a disc with large `s` are near its centre, uniformly in `t`. -/
lemma exists_polP_mem (j : Pr X.B) (b : Bool) {p : (NodedSurface.sigma X.Y).S → Prop} (hp : ∀ᶠ y in 𝓝 (pairPt (B := X.B) (j, b)), p y) : ∃ S : ℝ, ∀ y : ℝ × ℝ, S ≤ y.1 → p (polP X j b y) := by
  have h1 := (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).hol.exists_polar_nhds hp
  exact h1.imp fun S hS y hy => (hS y hy).2

include hχ in
/-- **The reading of the point at the interface pair `z`.** -/
theorem rd_ptN_iface (hM : ∀ j, Matched C j (𝒯 j)) (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ) (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (z : IfacePair X.B)
    {k₀ : ∀ m, (pS X (.inl z)) m} {S₁ : ℝ} (hk₀ : ∀ m, NearAt S₁ ((pS X (.inl z)).toBase m (k₀ m)) (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2))
    (hx₀ : ∀ m, NearAt S₁ ((pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m))) ((pS X (.inl z)).toBase m (k₀ m))) :
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S, S₀ ≤ S → ∀ (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m),
      (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x))).1 = (ZSp.par X.v₀).1 z + ((b.1.2.1 z).1, ((b.1.2.1 z).2, ((x.1.1 z).1, (x.1.1 z).2))) ∧
      NearAt S (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x))).2)
        ((pS X (.inl z)).toBase m (Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2 m (k₀ m + (0 + rhoN M (.inl z) m x.2)))) := by
  obtain ⟨S₂, h2⟩ := rd_add_iface C z (hM (.inl z)) (M (.inl z))
  have h3 : ∀ b, ∃ S : ℝ, ∀ y : ℝ × ℝ, S ≤ y.1 → ∀ w : (mapBundle 𝒜 h).nodVal, (mapBundle 𝒜 h).nodField w (polP X (.inl z) b y) = 0 := fun b =>
    exists_polP_mem (.inl z) b (nodField_zero_near (by cases b; exacts [(iface_punct z).1, (iface_punct z).2]))
  choose S₃ h3 using h3
  refine ⟨max (max S₁ S₂) (max (max C.T.s₁ 2) (max (S₃ false) (S₃ true))), zero_le_two.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))), fun S hS m b x => ?_⟩
  have hS1 : S₁ ≤ S := ((le_max_left _ _).trans (le_max_left _ _)).trans hS
  have hS2 : S₂ ≤ S := ((le_max_right _ _).trans (le_max_left _ _)).trans hS
  have hS4 : C.T.s₁ ≤ S := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hS
  have hS5 : 2 ≤ S := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hS
  have hS3 : ∀ b, S₃ b ≤ S := fun b => by
    cases b
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hS
    · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hS
  have a1 := rd_iface_congr C z (hp (ptN M χ x₀ m b x)) hS4 fun b' p hp => hv _ _ b' p (hS5.trans hp)
  have a2 := h2 S hS2 (SecSp.cen 𝒜 h X.v₀) (ptN M χ x₀ m b x) ((sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (shF M χ x₀ m x.1 x.2))
    fun b' p hp => by rw [val_ptN, h3 b' p ((hS3 b').trans hp), SecSp.val_cen]; rfl
  refine ⟨a1.1.trans ((C.T.rd_par z _).trans (congrFun (congrArg Prod.fst (par_cen_add m _ _)) z)), a1.2.trans' (a2.trans' ?_)⟩
  set r := rhoN M (.inl z) m x.2 with hr
  set y₀ := rhoN M (.inl z) m (x₀ m) with hy₀
  let Sh := fun k => Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2 k
  have a3 : (M (.inl z)).ρ 0 ((sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (shF M χ x₀ m x.1 x.2)) = Sh 0 ((pS X (.inl z)).toBase m r + (pS X (.inl z)).toBase m y₀) - (pS X (.inl z)).toBase m y₀ := by
    refine ((M (.inl z)).ρ.toBase_comm m _).symm.trans ((congrArg _ (ρ_shF M hχ x₀ (.inl z) m x.1 x.2)).trans ((map_sub _ _ _).trans (congrArg (· - (pS X (.inl z)).toBase m y₀) ?_)))
    exact ((Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2).toBase_comm m _).trans (congrArg _ (map_add _ _ _))
  have a4 : (pS X (.inl z)).toBase m (Sh m (k₀ m + (0 + r))) = Sh 0 ((pS X (.inl z)).toBase m r + (pS X (.inl z)).toBase m (k₀ m)) :=
    ((Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2).toBase_comm m _).trans (congrArg _ (by rw [zero_add, add_comm, map_add]))
  have a5 : NearAt S (Sh 0 ((pS X (.inl z)).toBase m r + (pS X (.inl z)).toBase m y₀)) (Sh 0 ((pS X (.inl z)).toBase m r + (pS X (.inl z)).toBase m (k₀ m))) :=
    ((NearAt.refl _).add ((hx₀ m).mono' hS1)).pairShear (by omega) (zero_le_two.trans hS5) (hχ (.inl z)).prof _
  have a6 := (((hk₀ m).mono' hS1).symm'.trans' ((hx₀ m).mono' hS1).symm')
  refine (NearAt.of_eq (congrArg (fun q : (pS X (.inl z)) 0 => unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2 + q) a3)).trans' ((a6.add (NearAt.refl _)).trans' ((NearAt.of_eq (add_sub_cancel _ _)).trans' (a5.trans' (.of_eq a4.symm))))

/-! ## 4. The estimate -/

/-- The gluing parameter `a(r, c^y - c^x, ϑ)` tends to `0` at `r = 0`. -/
lemma tendsto_coreGl {T : ℝ} (hT : 0 < T) (p : Par4) : Tendsto (coreGl T) (𝓝 (0, p)) (𝓝 0) := by
  have h0 : ((0 : ℝ), p) ∈ {q : ℝ × Par4 | (q.1, q.2.2.1 - q.2.1) ∈ rhoDomain T} := zero_mem_rhoDomain hT _
  have h1 : IsOpen {q : ℝ × Par4 | (q.1, q.2.2.1 - q.2.1) ∈ rhoDomain T} := (isOpen_rhoDomain T).preimage (by fun_prop)
  have h2 := ((contDiffOn_coreGl' T).continuousOn.continuousAt (h1.mem_nhds h0)).tendsto
  rwa [coreGl_zero] at h2

variable {V : Pr X.B → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)] {Ct : ∀ j, Set (V j)}
  {L : ∀ j, V j → ScOperator (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))))}
  {ev : PV X →L[ℝ] ∀ j, V j} {hev : ∀ b ∈ pvQ X, ev b ∈ univ.pi Ct}

set_option maxHeartbeats 800000 in
include hχ in
/-- **The estimate on the neck of the interface pair `z`** for the filled section in the variables `(b, (c, x))`, on every level, for all large `σ`. `k₀` is the reading of the centre near the ends, and `x₀` a section with this reading;
`α` gives the coordinates `(r_m, c^x_z, c^y_z)` of the parameters, `r_m` the parameter of the interface of `z`. -/
theorem neckEstimate_iface {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂)
    (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
    (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p))
    (hM : ∀ j, Matched C j (𝒯 j)) (z : IfacePair X.B) {P : orbits H} {γ : EmbeddedLoop E Q} {c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E))}
    {A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))} (hA : ContDiff ℝ ∞ A)
    (hread : ∀ p₀ : Par4, ∀ p ∈ W ∩ kquad X 𝒜 h, ∀ v : ℝ × Par4, cenPar p₀ v = (p.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1) →
        ReadsPair C (.inl z) s₂ (f p) (fillLvl (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀) (c.dataAt γ.2 hA P.1.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.1.k (contDiff_phY P.1.k p₀)) le_rfl (wtP X (.inl z)) (wtP_pos X (.inl z)) (wtP_mono X (.inl z)) X.hβ 0 v
          (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2)))
    (hG : GluingFamily (𝒯 (.inl z)) (Ct (.inl z)) (L (.inl z))) {α : V (.inl z) → ℝ × ℝ × ℝ} (hα : ∀ b : PV X, α (ev b (.inl z)) = (b.1 (ifaceIdx X.hB z), b.2.1 z))
    {k₀ : ∀ m, (pS X (.inl z)) m}
    (hg : IsNeckSection J (wtP_pos X (.inl z)) (wtP_mono X (.inl z)) le_rfl X.hβ (V (.inl z)) (Ct (.inl z)) (L (.inl z)) (ℝ × ℝ) fun m a =>
      orbSection P.1 le_rfl (wtP_pos X (.inl z)) (wtP_mono X (.inl z)) X.hβ c hA ((ZSp.par X.v₀).1 z) (χ (.inl z)) m (k₀ m) (orbGl (α a)))
    {S₁ : ℝ} (hk₀ : ∀ m, NearAt S₁ ((pS X (.inl z)).toBase m (k₀ m)) (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2))
    (hx₀ : ∀ m, NearAt S₁ ((pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m))) ((pS X (.inl z)).toBase m (k₀ m))) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ m, (pairSystem (h := h) 𝒯).NeckEstimateOver M Ct L hev (pv₀ X) σ m (.inl z) (filN M χ x₀ Φ f m) := by
  obtain ⟨S₂, h20, h2⟩ := rd_ptN_iface C M hχ x₀ hM hp hv z hk₀ hx₀
  obtain ⟨S₃, h3⟩ := formReads_of_readsPair C hM (.inl z) s₂
  set S := max S₂ (max S₃ ((𝒯 (.inl z)).s₀ + 2)) with hS
  refine ⟨S, fun σ hσ m => ?_⟩
  have hα0 : Tendsto (fun b : ↥(pvQ X) => coreGl P.1.T (cenPar ((ZSp.par X.v₀).1 z) (orbGl (α (ev b (.inl z)))))) (𝓝 (pv₀ X)) (𝓝 0) := by
    simp only [hα]
    refine (tendsto_coreGl P.1.T_pos ((ZSp.par X.v₀).1 z)).comp ?_
    have a1 : Continuous fun b : ↥(pvQ X) => cenPar ((ZSp.par X.v₀).1 z) (orbGl (b.1.1 (ifaceIdx X.hB z), b.1.2.1 z)) :=
      (contDiff_cenPar _).continuous.comp (orbGl.continuous.comp (((continuous_apply _).comp continuous_subtype_val.fst).prodMk ((continuous_apply z).comp continuous_subtype_val.snd.fst)))
    have a2 := a1.tendsto (pv₀ X)
    have a3 : cenPar ((ZSp.par X.v₀).1 z) (orbGl ((pv₀ X).1.1 (ifaceIdx X.hB z), (pv₀ X).1.2.1 z)) = (0, (ZSp.par X.v₀).1 z) := Prod.ext rfl (add_zero _)
    rwa [a3] at a2
  have hr : ContDiff ℝ ∞ fun c : CV X 𝒜 h => ((c.1 z, 0) : (ℝ × ℝ) × (pS X (.inl z)) m) := (((contDiff_apply ℝ (ℝ × ℝ) z).comp contDiff_fst).prodMk contDiff_const)
  refine (pairSystem (h := h) 𝒯).neckEstimateOver_orbit M c hA ((ZSp.par X.v₀).1 z) hχ (S := S) hG (b₀ := pv₀ X) rfl hα0 hg
    ((le_max_right _ _).trans (le_max_right _ _)) (by linarith) (w := fun _ c => c.1 z) (θ := fun _ c => thB c) (fun _ _ => rfl) (h := fun _ _ => 0)
    (contracts_const_iff.2 (hr.contDiffAt.hasStrictFDerivAt (by simp))) (StrongAt.const _) tendsto_const_nhds
    (Z := fun b x => unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x))).2) ?_
  obtain ⟨ε, hε, h4⟩ := exists_reads_filM C M hχ x₀ (Φ := Φ) hf hΦ m
  refine ⟨ε, hε, h4.mono fun b h5 x hx => ?_⟩
  obtain ⟨h6, h7⟩ := h5 x hx
  obtain ⟨h8, h9⟩ := h2 S (le_max_left _ _) m b x
  refine ⟨h7 (.inl z) S _ fun η hη => h3 S ((le_max_left _ _).trans (le_max_right _ _)) η _ ?_, h9⟩
  rw [hη]
  refine hread ((ZSp.par X.v₀).1 z) _ h6 _ ?_
  rw [h8, hα]
  refine Prod.ext ?_ (congrArg ((ZSp.par X.v₀).1 z + ·) ?_)
  · simp [cenPar, orbGl, phaseDir, dirϑ]; rfl
  · simp [orbGl, phaseDir, dirϑ]

end SFT.Filler
