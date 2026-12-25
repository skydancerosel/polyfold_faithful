import SFT.Building.BuildingConstants
import SFT.Building.NeckPairAt
import SFT.Fredholm.SmoothInverses

/-!
# One neighbourhood for all levels, for a building with its necks, constants and values at the nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 (Theorem 11.3, stated there without proof), Definition 18.21;
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 and §4.5 (Propositions 4.23 and 4.25); *Polyfold and Fredholm Theory*, §3.7.

`BuildingConstants` gives, on every level, uniform inverses for the parameters near the building; the neighbourhood of parameters may there depend on the level. Here the parameters are the gluing parameters
of all necks: `(r, c, c')`, `r ≥ 0`, at an interface pair (`r` determines the gluing length, and `c`, `c'` are translations in the direction of `ℝ`), and `a ∈ ℂ` at a node. The operators on the necks are the
linearizations `linGlued` at the glued maps, and not the filled linearizations `linFill` with the coefficients of the broken map: on the parts of the neck near the two ends `linGlued` is equal to the operator without
gluing also when the neck is glued. So there are parametrices at every parameter near `0`, on every level, and not only at `0`.

* **`NeckSystem.exists_hasParametrices`**: parametrices at every parameter near `0`, for a surface with necks.
* **`EndFields.hasSmoothInverses_glued`**: the smooth family of inverses, with the constants and the values at the nodes, over one neighbourhood for all levels.
* **`BuildingData.IsBuilding.exists_smooth_inverses`**: this for a building of all classes over any weight sequence, with all its necks.

The phases at the orbits, the values at the nodes and the parameters of the core, which change the coefficients of the operators without gluing, are not varied here. For them the condition at a parameter
`q` is `NeckSystem.hasParametrices_at` with the data which belong to `q`, together with `HasParametrices.conj` and `HasParametrices.of_constPert`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. A surface with necks -/

section System

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ}

/-- **Parametrices at every parameter near `0`** on every level, for the operators `D + ∑ η'_n (L_n(b_n) - L_n(0)) ρ_n`. -/
theorem NeckSystem.exists_hasParametrices (𝒮 : NeckSystem B A 𝒩 ι) (hℓ : 2 ≤ ℓ) {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)]
    [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] {Ct : ∀ n, Set (V n)}
    {L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι))} (hG : ∀ n, GluingFamily (𝒮.𝒯 n) (Ct n) (L n))
    {D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (hF : IsScFredholm D) (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) :
    ∃ O : Set (∀ n, V n), IsOpen O ∧ (0 : ∀ n, V n) ∈ O ∧ HasParametrices (fun b : ↥(univ.pi Ct) => (𝒮.necks M L).op D 0 b.1) {b | b.1 ∈ O} := by
  choose σ₀ hσ using fun n => (hG n).family
  let σ : ℝ := ∑ n, (|σ₀ n| + |(𝒮.𝒯 n).s₀|)
  have hle : ∀ n, |σ₀ n| + |(𝒮.𝒯 n).s₀| ≤ σ := fun n => Finset.single_le_sum (f := fun n => |σ₀ n| + |(𝒮.𝒯 n).s₀|) (fun _ _ => by positivity) (Finset.mem_univ n)
  have s0 : 0 ≤ σ := Finset.sum_nonneg fun _ _ => by positivity
  have s1 : ∀ n, σ₀ n ≤ σ := fun n => (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hle n))
  have s2 : ∀ n, (𝒮.𝒯 n).s₀ ≤ σ := fun n => (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hle n))
  choose O hO hO0 hOL using fun n => hσ n σ (s1 n)
  refine ⟨univ.pi O, isOpen_set_pi finite_univ fun n _ => hO n, fun n _ => hO0 n, HasParametrices.of_forall fun q hq => ?_⟩
  let θ : ↥(univ.pi Ct) → ∀ n, ↥(Ct n) := fun b n => ⟨b.1 n, b.2 n (mem_univ n)⟩
  have hθ : Continuous θ := continuous_pi fun n => ((continuous_apply n).comp continuous_subtype_val).subtype_mk _
  have h1 := 𝒮.hasParametrices_at M (θ q) (fun n (b : ↥(Ct n)) => L n b) (A₁ := fun n => L n 0) hD hF hΓ s0 s2 fun n => hOL n (θ q n) (hq n (mem_univ n))
  exact h1.comap hθ.continuousAt (Eventually.of_forall fun b => rfl)

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

open EndSystem.EndBundle in
/-- **The smooth family of inverses on a noded surface with necks**, with the constants `C` at the punctures and the values at the nodes. -/
theorem EndSystem.EndBundle.EndFields.hasSmoothInverses_glued (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (hΓ : ∀ x ∈ W.free.pts, x ∈ W.free.Γ) (𝒮 : NeckSystem B.free A 𝒩 ι)
    (M : ∀ n, NeckMaps B.isMatched_free (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] {Ct : ∀ n, Set (V n)}
    {L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι))} (hG : ∀ n, GluingFamily (𝒮.𝒯 n) (Ct n) (L n))
    {D : ScOperator (sec B.isMatched_free (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.free.sp ℓ hℓ)}
    (hD : ∀ m v y, B.free.ev hℓ m y (D m v) = B.free.cr A (fun z => sev B.isMatched_free (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (hF : IsScFredholm D) :
    (∃ S : (∀ n, V n) → ScOperator ((ScBanach.const (C × B.nodVal)).prod (sec B.isMatched_free (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) (B.free.sp ℓ hℓ),
      (∀ m, S 0 m = (Z.withNodes hB hA).crFull B.isMatched_free hA.free hℓ m) ∧ IsConstFamily (univ.pi Ct) ((𝒮.necks M L).op D 0) S) ∧
    ∀ S : (∀ n, V n) → ScOperator ((ScBanach.const (C × B.nodVal)).prod (sec B.isMatched_free (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) (B.free.sp ℓ hℓ),
      IsConstFamily (univ.pi Ct) ((𝒮.necks M L).op D 0) S → HasSmoothInverses (univ.pi Ct) S := by
  have hQ : IsPartialQuadrant (ScBanach.const (∀ n, V n)) (univ.pi Ct) := isPartialQuadrant_pi fun n => (hG n).quadrant
  constructor
  · choose O hO hO0 hs using fun n => (hG n).smooth
    refine ⟨_, fun m => ?_, isConstFamily_const hQ (isOpen_set_pi finite_univ fun n _ => hO n) (fun n _ => hO0 n) (Necks.isScSmooth_op (𝒮.necks M L) D (fun _ _ => rfl) hO hs)
      ((Z.withNodes hB hA).constOp B.isMatched_free hA.free hℓ)⟩
    refine ContinuousLinearMap.ext fun ⟨c, x⟩ => Eq.trans ?_ ((Z.withNodes hB hA).crFull_eq B.isMatched_free hA.free hℓ hD m c x).symm
    have e : (𝒮.necks M L).op D 0 0 = D := Necks.op_self _ _ _
    change (𝒮.necks M L).op D 0 0 m x + _ = _
    rw [e]; rfl
  · obtain ⟨O, hO, hO0, H⟩ := 𝒮.exists_hasParametrices hℓ M hG hD hF hΓ
    exact fun S hS => H.hasSmoothInverses hQ (fun n _ => (hG n).zero_mem) hO hO0 hS

end System

/-! ## 2. The theorem for a building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace BuildingData

variable {K : Type} [Finite K] {Y : K → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {d : WeightSequence J}
  {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ} (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The gluing parameters of one pair.** -/
theorem IsBuilding.exists_gluing [T2Space Q] (hn : 2 ≤ n) (hι : Fintype.card ι = finrank ℝ E) (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (h : B.punct.Finite)
    {δ : ℕ → ℝ} (𝓔 : PairEnds (B.ends d h).free δ) (hp : B.IsIface (𝓔.x true) (𝓔.x false) ∨ B.IsNode (𝓔.x true) (𝓔.x false) ∧ ∀ b, 𝓔.x b ∉ B.punct)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free) (mapTerm 𝒜 B.a B.u) 𝓔 ι) (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V) (Ct : Set V)
      (L : V → ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι))), IsGluingNeck J h0 hmono hℓ hβ V Ct L ∧ GluingFamily 𝒯 Ct L := by
  have hδ : ∀ m, δ m < 2 * Real.pi := fun m => by rw [← 𝓔.wt true m]; exact (B.ends d h).lt m _
  rcases hp with hp | ⟨hp, hpt⟩
  · obtain ⟨P, hP⟩ := (hB 0).exists_orbit (z := 𝓔.x true) (Or.inl (Or.inr ⟨_, hp⟩))
    have hP' : B.orbit (𝓔.x false) = some P := ((hB 0).orbit_iface _ _ hp).symm.trans hP
    obtain ⟨cx, γ₁, h1⟩ := IsBuilding.orbitEndAt_chart hB h hP (Or.inl rfl) (fun m => (hB m).end_pos _ (Or.inr ⟨_, hp⟩) P hP) (𝓔.disk true).hol
    obtain ⟨cy, γ₂, h2⟩ := IsBuilding.orbitEndAt_chart hB h hP' (Or.inr rfl) (fun m => (hB m).end_neg _ (Or.inr ⟨_, hp⟩) P hP') (𝓔.disk false).hol
    obtain ⟨m, ϑ, l1, l2⟩ := exists_phase h1.mem h1.mem h2.mem
    obtain ⟨c₀, e, 𝒥, e1, e2, e3, hA, hE⟩ := exists_orbitTube hn J P.2 h1.mem hι
    have q1 : ∀ t : ℝ, γ₁.1 ((1 * P.1.k * t : ℝ) : S¹) = γ₁.1 ((P.1.k * t + phX (cx, cy, m, ϑ) 0 : ℝ) : S¹) := fun t => by
      rw [l1, show phX (cx, cy, m, ϑ) 0 = m by simp [phX]]
    have q2 : ∀ t : ℝ, γ₂.1 ((-1 * P.1.k * t : ℝ) : S¹) = γ₁.1 ((P.1.k * (-t) + phY P.1.k (cx, cy, m, ϑ) 0 : ℝ) : S¹) := fun t => by
      rw [l2, show phY P.1.k (cx, cy, m, ϑ) 0 = m + (P.1.k : ℤ) * ϑ by simp [phY]]
    obtain ⟨𝒯, h₀, hh, hN⟩ := exists_orbitGluing 𝒜 (IsBuilding.isSmoothCylMap hB h).free 𝓔 hι h1.free h2.free h1.mem c₀ e1 e2 e3 hA hE (cx, cy, m, ϑ) q1 q2 h0 hmono hδ hℓ hβ
    exact ⟨𝒯, _, _, _, inferInstance, _, _, .orbit P.2 h1.mem c₀ hA hE (cx, cy, m, ϑ) hh, hN⟩
  · have hp' : B.IsNode (𝓔.x false) (𝓔.x true) := ⟨by rw [Sym2.eq_swap]; exact hp.1, hp.2.symm⟩
    have hu : B.u (𝓔.x false) = B.u (𝓔.x true) := ((hB 0).nodal _ _ hp').2.2.2
    have h1 := (IsBuilding.nodeEndAt_chart hB h hp (hpt true) (𝓔.disk true).hol).free
    have h2 := (IsBuilding.nodeEndAt_chart hB h hp' (hpt false) (𝓔.disk false).hol).free
    rw [hu] at h2
    obtain ⟨κ, J₀, hκ, hq, hJ, hc, hJ2⟩ := exists_pointChart (ι := ι) hι J (B.u (𝓔.x true))
    have s1 : ContDiff ℝ ∞ fun x : ℂ × (ι → ℝ) => J₀ x.2 := hJ.comp contDiff_snd
    have s4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4 := fun p hp => mem_ball_zero_iff.1 hp
    have s5 : ∀ᶠ x in 𝓝 ((0 : ℂ), κ (B.u (𝓔.x true))), ∀ v, J₀ x.2 (J₀ x.2 v) = -v := (continuous_snd.tendsto ((0 : ℂ), κ (B.u (𝓔.x true)))).eventually hJ2
    obtain ⟨𝒯, h₀, hh, hN⟩ := exists_nodeGluing 𝒜 (IsBuilding.isSmoothCylMap hB h).free 𝓔 s1 h1 h2 hκ hq hc s5 (fun _ _ => rfl) s4 h0 hmono hδ hℓ hβ
    exact ⟨𝒯, _, _, _, inferInstance, _, _, .node s1 hκ hq hc s4 hh, hN⟩

open Classical in
/-- The gluing parameters of all pairs, for the discs `𝔅` around the punctures and the nodal points. -/
theorem IsBuilding.exists_gluings [T2Space Q] (hn : 2 ≤ n) (hι : Fintype.card ι = finrank ℝ E) (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (𝔅 : BuildingDisks B) (h : B.punct.Finite)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒮 : NeckSystem (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free) (mapTerm 𝒜 B.a B.u) (NodedSurface.sigma Y).nodes ι) (h0 : ∀ e, 0 < 𝒮.δ e 0)
      (V : (NodedSurface.sigma Y).nodes → Type) (_ : ∀ e, NormedAddCommGroup (V e)) (_ : ∀ e, NormedSpace ℝ (V e)) (_ : ∀ e, FiniteDimensional ℝ (V e)) (Ct : ∀ e, Set (V e))
      (L : ∀ e, V e → ScOperator (pairSc (ℓ + 1) (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)) (pairSc ℓ (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι))),
      (∀ e, s((𝒮.𝓔 e).x true, (𝒮.𝓔 e).x false) = e.1 ∧ ∀ b, (𝒮.𝓔 e).φ b = 𝔅.chart ((𝒮.𝓔 e).x b)) ∧ (∀ e, IsGluingNeck J (h0 e) (𝒮.hmono e) hℓ hβ (V e) (Ct e) (L e)) ∧
        ∀ e, GluingFamily (𝒮.𝒯 e) (Ct e) (L e) := by
  obtain ⟨pt, a1, a2, a3⟩ := exists_pairing (hB 0)
  have hpt : ∀ e b, pt e b ∈ (NodedSurface.sigma Y).nodalPts := fun e b => ⟨e.1, e.2, by rw [← a1 e]; cases b; exacts [Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _]⟩
  have hpW : ∀ e b, pt e b ∈ (B.ends d h).pts := fun e b => ((hB 0).mem_pts h).2 (Or.inr (hpt e b))
  have horb : ∀ e b, B.orbit (pt e b) = B.orbit (pt e true) := fun e b => by
    cases b
    · rcases a2 e with h1 | ⟨-, h1⟩
      · exact ((hB 0).orbit_iface _ _ h1).symm
      · rw [((hB 0).orbit_none _).2 (h1 false), ((hB 0).orbit_none _).2 (h1 true)]
    · rfl
  let δ : (NodedSurface.sigma Y).nodes → ℕ → ℝ := fun e m => (d.δ m).δ (B.orbit (pt e true))
  have h0 : ∀ e, 0 < δ e 0 := fun e => (d.δ 0).pos _
  have hmono : ∀ e, StrictMono (δ e) := fun e => d.strictMono _
  let 𝓔 : ∀ e, PairEnds (B.ends d h).free (δ e) := fun e =>
    { x := pt e
      φ := fun b => 𝔅.chart (pt e b)
      mem := fun b => by rw [EndSystem.free_pts]; exact hpW e b
      disk := fun b => (𝔅.isDisk (hB 0) (hpW e b)).free
      disj := 𝔅.disjoint_disc (Or.inr (hpt e true)) (Or.inr (hpt e false)) fun h' => by have := a3 (a₁ := (e, true)) (a₂ := (e, false)) h'; simp at this
      wt := fun b m => congrArg (d.δ m).δ (horb e b) }
  choose 𝒯 V i1 i2 i3 Ct L hF hL using fun e => IsBuilding.exists_gluing 𝒜 hn hι hB h (𝓔 e) (a2 e) (h0 e) (hmono e) hℓ hβ
  let 𝒮 : NeckSystem (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free) (mapTerm 𝒜 B.a B.u) (NodedSurface.sigma Y).nodes ι :=
    { δ := δ
      h0 := fun e => (h0 e).le
      hmono := hmono
      𝓔 := 𝓔
      disj := fun e e' hne b b' => 𝔅.disjoint_disc (Or.inr (hpt e b)) (Or.inr (hpt e' b')) fun h' => hne (congrArg Prod.fst (a3 (a₁ := (e, b)) (a₂ := (e', b')) h'))
      𝒯 := 𝒯 }
  exact ⟨𝒮, h0, V, i1, i2, i3, Ct, L, fun e => ⟨a1 e, fun _ => rfl⟩, hF, hL⟩

set_option maxHeartbeats 400000 in
open Classical EndSystem.EndBundle in
/-- **One neighbourhood for all levels, for a building with all its necks, the constants and the values at the nodes.** Let the building be of class `(3 + m, δ_m)` for all `m`, `(δ_m)` any weight sequence, and
let `C` be any space of asymptotic constants. For every interface pair and every node `e` there is the family `L_e` of the linearized operators at the glued maps on its neck, over the partial quadrant `C̃_e` of
its gluing parameters. Let `D` be the linearized operator on the sections which vanish at the ends, `T_b = D + ∑ η'_e (L_e(b_e) - L_e(0)) ρ_e`. Then for every sc-smooth family
`S_b(c, x) = T_b x + Z' x + K_b c + R_b(c, x)`, `c ∈ C ⊕ nodVal`, as in `ConstPert` at every parameter near `0`:

`S_0` is sc-Fredholm, and for every splitting there is one open neighbourhood `V` of `0`, the same for all levels, with sc-isomorphisms `L_b = P_Y S_b|_X` for `b ∈ V ∩ ∏ C̃_e`; they have a lower bound on every
level, uniform on `V`, and `(b, y) ↦ L_b⁻¹ y` is sc-smooth.

Such families exist, with `S_0` the linearized operator itself. -/
theorem IsBuilding.exists_smooth_inverses [T2Space Q] (hn : 2 ≤ n) (hι : Fintype.card ι = finrank ℝ E) (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (𝔅 : BuildingDisks B) (h : B.punct.Finite)
    [Fintype (NodedSurface.sigma Y).nodes] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (Z : (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).EndFields (mapTerm 𝒜 B.a B.u) C) :
    ∃ (𝒮 : NeckSystem (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free (mapTerm 𝒜 B.a B.u) (NodedSurface.sigma Y).nodes ι) (h0 : ∀ e, 0 < 𝒮.δ e 0)
      (V : (NodedSurface.sigma Y).nodes → Type) (_ : ∀ e, NormedAddCommGroup (V e)) (_ : ∀ e, NormedSpace ℝ (V e)) (_ : ∀ e, FiniteDimensional ℝ (V e)) (Ct : ∀ e, Set (V e))
      (L : ∀ e, V e → ScOperator (pairSc (ℓ + 1) (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)) (pairSc ℓ (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)))
      (D : ScOperator (sec (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.sp ℓ hℓ)),
      (∀ e, s((𝒮.𝓔 e).x true, (𝒮.𝓔 e).x false) = e.1 ∧ ∀ b, (𝒮.𝓔 e).φ b = 𝔅.chart ((𝒮.𝓔 e).x b)) ∧ (∀ e, IsGluingNeck J (h0 e) (𝒮.hmono e) hℓ hβ (V e) (Ct e) (L e)) ∧
        IsPartialQuadrant (ScBanach.const (∀ e, V e)) (univ.pi Ct) ∧ (0 : ∀ e, V e) ∈ univ.pi Ct ∧
        (∀ m v y, (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.ev hℓ m y (D m v) = (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.cr (mapTerm 𝒜 B.a B.u)
          (fun z => sev (isMatched_free _) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) ∧
        (∀ e, Nonempty (NeckMaps (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (𝒮.𝒯 e) hℓ (𝒮.h0 e) (𝒮.hmono e))) ∧
        ∀ M : ∀ e, NeckMaps (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (𝒮.𝒯 e) hℓ (𝒮.h0 e) (𝒮.hmono e),
        (∃ S : (∀ e, V e) → ScOperator ((ScBanach.const (C × (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).nodVal)).prod
            (sec (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.sp ℓ hℓ),
          (∀ m, S 0 m = (Z.withNodes (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _)).crFull (isMatched_free _) (isZeroOrder_mapTerm 𝒜 _).free hℓ m) ∧
            IsConstFamily (univ.pi Ct) ((𝒮.necks M L).op D 0) S) ∧
        ∀ S : (∀ e, V e) → ScOperator ((ScBanach.const (C × (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).nodVal)).prod
            (sec (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.sp ℓ hℓ),
          IsConstFamily (univ.pi Ct) ((𝒮.necks M L).op D 0) S → HasSmoothInverses (univ.pi Ct) S := by
  have hp := IsBuilding.exists_gluings 𝒜 hn hι hB 𝔅 h hℓ hβ
  have hA := isZeroOrder_mapTerm 𝒜 (IsBuilding.isSmoothCylMap hB h).free
  have has := isAsymptotic_free 𝒜 (IsBuilding.isSmoothCylMap hB h) (IsBuilding.hasOrbitEnds hB h)
  rw [mapBundle_free 𝒜 (IsBuilding.isSmoothCylMap hB h)] at hp hA has
  obtain ⟨𝒮, h0, V, i1, i2, i3, Ct, L, h1, h2, h3⟩ := hp
  obtain ⟨D, hD⟩ := EndSystem.EndBundle.exists_crOp (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) hA hℓ
  have hF := (EndSystem.EndBundle.isScFredholm_of_ends (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) hA hℓ has hD).1
  refine ⟨𝒮, h0, V, i1, i2, i3, Ct, L, D, h1, h2, isPartialQuadrant_pi fun e => (h3 e).quadrant, fun e _ => (h3 e).zero_mem, hD,
    fun e => nonempty_neckMaps _ (𝒮.𝒯 e) hℓ _ _ (mem_free_Γ _), fun M => ?_⟩
  exact EndSystem.EndBundle.EndFields.hasSmoothInverses_glued Z (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ (mem_free_Γ _) 𝒮 M h3 hD hF

end BuildingData

end SFT
