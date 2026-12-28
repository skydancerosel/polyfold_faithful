import SFT.Compactness.FloorSteps
import SFT.Compactness.FormsComp
import SFT.Compactness.InsertNodes
import SFT.Compactness.InsertMarked

/-!
# A trivial cylinder can be inserted

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  Let `x` be a nodal point or a marked point of the limit, of kind `(P, b)`, and let `τ_n` be shifts between those of the two sides, with distances tending to `∞`.
On the neck at `x`, in the coordinate `z`, the `ℝ`-component is near `±T s` plus a constant, with `|z| = e^{-2πs}`.  So `τ_n` is reached at the depth `r_n = e^{-2πL_n}`, `L_n = (τ_n - σ_n) / (±T)`, and a sphere is inserted there.  The proofs are ours.

* `depth`, `neckLen_depth`, `tendsto_depth_zero`, `tendsto_div_depth`: the depth `r_n`; it tends to `0`, and `|c_n| / r_n` tends to `0`.
* `exists_insert`: the insertion for given `r_n`.
* **`insertsExist`**: the statement `InsertsExist`, for a proper embedding `Φ` and positive rates which are the same for the two signs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {N M : ℕ} {Φ : Q → RN N} {rate : EndKind H → ℝ}

/-! ## 1. The depth -/

/-- **The depth** at which the `ℝ`-component has changed by `d`: `e^{-2πd/T}` with the slope `T` of the kind. -/
def depth (κ : EndKind H) (d : ℝ) : ℝ := Real.exp (-(2 * Real.pi * (d / κ.slope)))

theorem depth_pos (κ : EndKind H) (d : ℝ) : 0 < depth κ d := Real.exp_pos _

theorem neckLen_depth (κ : EndKind H) (d : ℝ) : neckLen (depth κ d : ℂ) = d / κ.slope := by
  rw [neckLen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (depth_pos κ d), depth, Real.log_exp, neg_neg]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem slope_some (P : orbits H) (b : Bool) : EndKind.slope (some (P, b)) = bsgn b * P.1.T := rfl

theorem slope_ne_zero (P : orbits H) (b : Bool) : EndKind.slope (some (P, b)) ≠ 0 := by
  rw [slope_some]; exact mul_ne_zero (by cases b <;> simp [bsgn]) P.1.T_pos.ne'

theorem div_slope (P : orbits H) (b : Bool) (d : ℝ) : d / EndKind.slope (some (P, b)) = bsgn b * d / P.1.T := by
  rw [slope_some]; cases b <;> simp [bsgn, div_neg, neg_div]

theorem tendsto_div_slope (P : orbits H) (b : Bool) {d : ℕ → ℝ} (h : Tendsto (fun n => bsgn b * d n) atTop atTop) : Tendsto (fun n => d n / EndKind.slope (some (P, b))) atTop atTop := by
  simp only [div_slope]; exact h.atTop_div_const P.1.T_pos

theorem tendsto_exp_neg {L : ℕ → ℝ} (h : Tendsto L atTop atTop) : Tendsto (fun n => Real.exp (-(2 * Real.pi * L n))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop (by positivity))

theorem tendsto_depth_zero (P : orbits H) (b : Bool) {d : ℕ → ℝ} (h : Tendsto (fun n => bsgn b * d n) atTop atTop) : Tendsto (fun n => depth (some (P, b)) (d n)) atTop (𝓝 0) :=
  tendsto_exp_neg (tendsto_div_slope P b h)

theorem norm_eq_exp {c : ℂ} (hc : c ≠ 0) : ‖c‖ = Real.exp (-(2 * Real.pi * neckLen c)) := by
  rw [two_pi_neckLen, neg_neg, Real.exp_log (norm_pos_iff.2 hc)]

/-- **The other end of the neck is far from the depth**: `|c_n| / r_n → 0`.  Here `e_n` is the difference of the shifts of the two sides. -/
theorem tendsto_div_depth (P : orbits H) (b : Bool) {d e : ℕ → ℝ} {c : ℕ → ℂ} {v : ℝ} (hc : ∀ n, c n ≠ 0) (h1 : Tendsto (fun n => bsgn b * (e n - d n)) atTop atTop)
    (h2 : Tendsto (fun n => e n - EndKind.slope (some (P, b)) * neckLen (c n)) atTop (𝓝 v)) : Tendsto (fun n => ‖c n‖ / depth (some (P, b)) (d n)) atTop (𝓝 0) := by
  have h3 := tendsto_exp_neg ((h2.div_const (EndKind.slope (some (P, b)))).neg.add_atTop (tendsto_div_slope P b h1))
  refine h3.congr fun n => ?_
  have h4 := slope_ne_zero P b
  rw [norm_eq_exp (hc n), depth, ← Real.exp_sub]
  congr 1; field_simp; ring

/-! ## 2. The insertion for given depths -/

section Insert

variable [T2Space Q] [CompactSpace Q] {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S]

/-- **The insertion for given depths `r_n`**, with a disc `ψ` at `x` in which the maps have the form of `(P, b)`. -/
theorem exists_insert {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {ν : ∀ n, Measure (Y n).S} (hB : ∀ n, (B n).IsCurveBuilding J) (hν : ∀ n y, ν n {y} = 0) (hΦ : IsProperEmbedding E Φ) (hrate : ∀ κ, 0 < rate κ) (hflip : ∀ κ, rate (EndKind.flip κ) = rate κ)
    (D : GluedSeq Y) {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q} {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κm : Fin M → EndKind H} {cm mm : Fin M → ℝ} {qm : Fin M → Q}
    (hD : LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀) (hN : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hM : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm) (hχ : MarkedDiscs D χ)
    {x : D.X.S} (hxs : x ∈ nodalPts D.X ∨ x ∈ range D.X.marked) {ψ : OpenPartialHomeomorph D.X.S ℂ} (hx : AttachDisk D.𝒟 x ψ) (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (hdis : ∀ i, D.X.marked i ≠ x → Disjoint ((χ i).symm '' closedBall 0 1) (ψ.symm '' closedBall 0 1))
    {P : orbits H} {b : Bool} {S C : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {cx mx : ℝ} {qx : Q} (hX : SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ x ψ (fun _ => ψ.symm) (some (P, b)) S C (rate (some (P, b))) c m q cx mx qx)
    (hXn : ∀ y : nodalPts D.X, y.1 = x → κ y = some (P, b) ∧ c₀ y = cx ∧ m₀ y = mx ∧ q₀ y = qx) (hXm : ∀ i, D.X.marked i = x → κm i = some (P, b) ∧ cm i = cx ∧ mm i = mx ∧ qm i = qx)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, twoScale.1 * ‖parAt x (D.c n)‖ < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : ∀ n, τ n = σ n x + EndKind.slope (some (P, b)) * neckLen (r n)) :
    ∃ (G : GluedPresentation (attach D.X x) Y) (b₁ : S2 → ℝ) (w₁ : S2 → Q) (κ' : nodalPts (attach D.X x) → EndKind H) (c₁ m₁ ϑ₁ : nodalPts (attach D.X x) → ℝ) (q₁ : nodalPts (attach D.X x) → Q) (χ' : Fin M → OpenPartialHomeomorph (attach D.X x).S ℂ) (cm' mm' : Fin M → ℝ) (qm' : Fin M → Q),
      LimitData (E := E) G.toGluedSeq (fun n => (B n).a) (fun n => (B n).u) ν (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : D.X.S ⊕ S2 → Q) ∧
      NodeForms G.toGluedSeq B Φ (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : D.X.S ⊕ S2 → Q) rate κ' c₁ m₁ ϑ₁ q₁ ∧
      MarkedFormsStd G.toGluedSeq B Φ (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : D.X.S ⊕ S2 → Q) rate χ' κm cm' mm' qm' ∧ MarkedDiscs G.toGluedSeq χ' ∧
      κ' (nodeBase D.X x) = some (P, b) ∧ (∀ y, κ' (nodeOld x y) = κ y) ∧ (∀ n, (G.c n).at' (nodeBase D.X x) ≠ 0) ∧ (∀ n y, (G.c n).at' (nodeOld x y) = 0 ↔ (D.c n).at' y = 0) ∧
      (∀ q ∉ nodalPts D.X, q ≠ x → ∀ᶠ n in atTop, (B n).floor (G.toY n (Sum.inl q : D.X.S ⊕ S2)) = (B n).floor (D.toY n q)) ∧
      ∀ s : S2, (Sum.inr s : D.X.S ⊕ S2) ∉ nodalPts (attach D.X x) → ∀ q ∈ connectedComponent x, q ∉ nodalPts D.X → ∀ᶠ n in atTop, (B n).floor (G.toY n (Sum.inr s : D.X.S ⊕ S2)) = (B n).floor (D.toY n q) := by
  have h1 := fun s (hs1 : s ≠ inftyS) (hs0 : s ≠ zeroS) => hX.smoothConv hB hΦ hx hk (hrate _) hr hr0 har hτ hs1 hs0
  have h2 := hχ.attach D twoScale hx hk r hr hr2 hc hr0 har hdis
  refine ⟨(D.attach twoScale hx hk r hr hr2 hc hr0 har).presentation, cylA (some (P, b)) cx, cylU P b mx, _, _, _, _, _, _, _, _, _,
    hD.attach D twoScale hx hk r hr hr2 hc hr0 har hxs hν (fun s hs1 hs0 => (h1 s hs1 hs0).1) fun s hs1 hs0 => (h1 s hs1 hs0).2,
    hN.attach D twoScale hx hk r hr hr2 hc hr0 har hrate hflip hX hXn hτ, hM.attach D twoScale hx hk r hr hr2 hc hr0 har h2 hrate hX hXm hτ, h2,
    attachFn_base _ _ _, attachFn_old _ _ _, fun n h => ?_, at_old_eq_zero D twoScale hx hk r hr hr2 hc hr0 har,
    fun q hq hqx => (eventually_attach_inl D twoScale hx hk r hr hr2 hc hr0 har hq hqx).mono fun n h => congrArg (B n).floor h,
    fun s hs q hq hq' => eventually_floor_attach_inr D twoScale hx hk r hr hr2 hc hr0 har (F := fun n => (B n).floor) (fun n => (hB n).floor_const) hs hq hq'⟩
  have h3 : (2 * r n : ℂ) = 0 := (attachPar_base (x := x) (l := twoScale) (hr := hr n) (hr2 := hr2 n) (hc := hc n)).symm.trans h
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (hr n).ne') h3

end Insert

/-! ## 3. The statement `InsertsExist` -/

/-- **A trivial cylinder can be inserted**, [BEHWZ], 10.2.4: the statement `InsertsExist`. -/
theorem insertsExist [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) (hrate : ∀ κ, 0 < rate κ) (hflip : ∀ κ, rate (EndKind.flip κ) = rate κ) : InsertsExist J Φ rate := by
  intro M Y _ _ B ν hB hν D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm hD hN hM hχ x P b τ hxk h1 h2
  -- the disc at `x`
  obtain ⟨ψ, S, C, c, m, q, cx, mx, qx, hxs, hx, hk, hdis, hX, hXn, hXm⟩ : ∃ (ψ : OpenPartialHomeomorph D.X.S ℂ) (S C : ℝ) (c m : ℕ → ℝ) (q : ℕ → Q) (cx mx : ℝ) (qx : Q), (x ∈ nodalPts D.X ∨ x ∈ range D.X.marked) ∧ AttachDisk D.𝒟 x ψ ∧ (∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) ∧
      (∀ i, D.X.marked i ≠ x → Disjoint ((χ i).symm '' closedBall 0 1) (ψ.symm '' closedBall 0 1)) ∧ SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ x ψ (fun _ => ψ.symm) (some (P, b)) S C (rate (some (P, b))) c m q cx mx qx ∧
      (∀ y : nodalPts D.X, y.1 = x → κ y = some (P, b) ∧ c₀ y = cx ∧ m₀ y = mx ∧ q₀ y = qx) ∧ ∀ i, D.X.marked i = x → κm i = some (P, b) ∧ cm i = cx ∧ mm i = mx ∧ qm i = qx := by
    rcases hxk with ⟨y, rfl, hy⟩ | ⟨i, rfl, hi⟩
    · obtain ⟨S, C, c, m, q, h3⟩ := hN.form y
      rw [hy] at h3
      refine ⟨D.𝒟.chart y, S, C, c, m, q, _, _, _, Or.inl y.2, attachDisk_nodal y, fun n q hq => ?_, fun i _ => ?_, h3, fun y' h => ?_, fun i h => ?_⟩
      · exact D.agrees n y q ((attachDisk_nodal (𝒟 := D.𝒟) y).norm_image.1 hq)
      · have h4 := (hχ.disc i).disjoint y fun h => GWMemoir.General.marked_not_mem_nodalPts i (h ▸ y.2)
        exact (h4.mono_left fun p hp => (attachDisk_nodal (𝒟 := D.𝒟) y).norm_image.1 hp).symm
      · obtain rfl : y' = y := Subtype.ext h
        exact ⟨hy, rfl, rfl, rfl⟩
      · exact absurd (h ▸ y.2) (GWMemoir.General.marked_not_mem_nodalPts i)
    · obtain ⟨S, C, c, m, q, h3⟩ := hM.form i
      rw [hi] at h3
      refine ⟨χ i, S, C, c, m, q, _, _, _, Or.inr ⟨i, rfl⟩, hχ.disc i, hχ.struct i, fun i' h => hχ.disjoint i' i fun h' => h (congrArg _ h'), h3, fun y h => ?_, fun i' h => ?_⟩
      · exact absurd (h ▸ y.2) (GWMemoir.General.marked_not_mem_nodalPts i)
      · obtain rfl : i' = i := D.X.marked.injective h
        exact ⟨hi, rfl, rfl, rfl⟩
  -- the depth
  have hr0 := tendsto_depth_zero P b h1
  have har : Tendsto (fun n => ‖parAt x (D.c n)‖ / depth (some (P, b)) (τ n - σ n x)) atTop (𝓝 0) := by
    by_cases hxn : x ∈ nodalPts D.X
    · have h3 : ∀ n, parAt x (D.c n) = (D.c n).at' ⟨x, hxn⟩ := fun n => parAt_of_eq x _ rfl
      simp only [h3]
      rcases hN.par ⟨x, hxn⟩ with h4 | h4
      · simp only [h4, norm_zero, zero_div]; exact tendsto_const_nhds
      · have h5 := hN.shift ⟨x, hxn⟩ (Or.inl h4)
        rw [(hXn ⟨x, hxn⟩ rfl).1] at h5
        exact tendsto_div_depth P b (e := fun n => σ n (partner ⟨x, hxn⟩).1 - σ n x) h4 ((h2 ⟨x, hxn⟩ rfl h4).congr fun n => by ring) h5
    · simp only [parAt_of_notMem hxn, norm_zero, zero_div]; exact tendsto_const_nhds
  -- the subsequence
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hr0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).and (har.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)))
  have hφ : StrictMono fun n => n + n₀ := fun a b h => Nat.add_lt_add_right h n₀
  have hc : ∀ n, twoScale.1 * ‖parAt x (D.c (n + n₀))‖ < depth (some (P, b)) (τ (n + n₀) - σ (n + n₀) x) := fun n => by
    have h3 := (hn₀ (n + n₀) (Nat.le_add_left _ _)).2
    rw [div_lt_iff₀ (depth_pos _ _)] at h3
    change (2 : ℝ) * _ < _
    linarith
  obtain ⟨G, b₁, w₁, κ', c₁, m₁, ϑ₁, q₁, χ', cm', mm', qm', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := exists_insert (J := J) (rate := rate) (fun n => hB (n + n₀)) (fun n => hν (n + n₀)) hΦ hrate hflip (D.comp hφ) (hD.comp hφ) (hN.comp hφ) (hM.comp hφ) (hχ.comp hφ) (x := x) hxs (ψ := ψ) hx (fun n => hk (n + n₀)) hdis (hX.comp hφ) hXn hXm
    (r := fun n => depth (some (P, b)) (τ (n + n₀) - σ (n + n₀) x)) (fun n => depth_pos _ _) (fun n => (hn₀ (n + n₀) (Nat.le_add_left _ _)).1) hc (hr0.comp hφ.tendsto_atTop) (har.comp hφ.tendsto_atTop) (τ := fun n => τ (n + n₀)) fun n => by
      rw [neckLen_depth, mul_div_cancel₀ _ (slope_ne_zero P b)]; ring
  exact ⟨_, hφ, G, b₁, w₁, κ', c₁, m₁, ϑ₁, q₁, χ', cm', mm', qm', e1, e2, e3, e4, e5, e6, e7, fun y h n h' => h _ ((e8 n y).1 h'), fun y h n => (e8 n y).2 (h _), e9, e10⟩

end SFT.Compactness
