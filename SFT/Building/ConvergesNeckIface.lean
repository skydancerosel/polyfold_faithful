import SFT.Building.ConvergesNeckCyl
import SFT.Building.ConvergesFields

/-!
# The coordinates of convergent buildings at the interfaces and the free punctures

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.4, 7.3 and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147),
Lecture 10 and 17.1.

Let the `J̃`-holomorphic buildings `B_n`, with bounded `ω`-area, converge to `B`, and let `v₀` be the map of `B` as an element of the space of maps.

* `limEnd_lower`, `limEnd_upper`, `limEnd_free`: the map of `B` at the two ends of an interface and at a free puncture.
* **`DomRep.exists_iface_coords`**: at an interface, the maps of the `B_n` have the coordinates `(r_n, P_n, h_n)` of the charts, with `r_n` given by the shifts of the floors, and `P_n → P(v₀)`, `h_n → h(v₀)` in the
  full weighted norm.
* **`DomRep.exists_free_coords`**: the same at a free puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {B : BuildingData H (NodedSurface.sigma X)} {P₁ F₀ : Set (NodedSurface.sigma X).S}
  {J : H.CompatibleJ} {δ : WeightSequence J} {N : ℕ}

/-! ## 1. The map of the limit -/

section Limit

variable {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀)
include hv

theorem read_center {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ((B.a ((NodedSurface.sigma X).polar (𝔅.chart z) p), L.emb (B.u ((NodedSurface.sigma X).polar (𝔅.chart z) p))) : Tgt N) = mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma X).polar (𝔅.chart z) p) :=
  (hv.1 _ fun h => polar_notMem_special 𝔅 hz hp (Or.inl h)).symm

/-- **The lower end of an interface.** -/
theorem limEnd_lower (z : IfacePair B) {O : orbits H} (hO : B.orbit z.1.1 = some O) {γ : EmbeddedLoop E Q} (hγ : L.γ z.1.1 = γ.1) :
    ∃ C, LimEnd B (𝔅.chart z.1.1) L.emb O.1 γ.1 true ((ZSp.par v₀).1 z).1 ((ZSp.par v₀).1 z).2.2.1 C
      (evP (N := N) (δ := (ifaceOrb δ L hB z).δ) (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) fun c => (ifaceH 𝔅 L hB z v₀ c).1) := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_evP (N := N) (δ := (ifaceOrb δ L hB z).δ) (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono)
  refine ⟨_, fun p hp => ?_, mul_nonneg hC (norm_nonneg _), fun p hp => h1 _ p hp, fun ε hε => tail_evP _ hε⟩
  rw [read_center hv (Or.inl (Or.inl (Or.inr ⟨_, z.2⟩))) hp, mapOf_lower 𝔅 L z v₀ hp, hγ, perOf_of hO, covOf_of hO, sgn_true, one_mul]
  rfl

/-- **The upper end of an interface.** -/
theorem limEnd_upper (z : IfacePair B) {O : orbits H} (hO : B.orbit z.1.1 = some O) {γ : EmbeddedLoop E Q} (hγ : L.γ z.1.1 = γ.1) :
    ∃ C, LimEnd B (𝔅.chart z.1.2) L.emb O.1 γ.1 false ((ZSp.par v₀).1 z).2.1 (((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2) C
      (evN (N := N) (δ := (ifaceOrb δ L hB z).δ) (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) fun c => (ifaceH 𝔅 L hB z v₀ c).2) := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_evN (N := N) (δ := (ifaceOrb δ L hB z).δ) (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono)
  refine ⟨_, fun p hp => ?_, mul_nonneg hC (norm_nonneg _), fun p hp => h1 _ p hp, fun ε hε => tail_evN _ hε⟩
  rw [read_center hv (Or.inl (Or.inr (Or.inr ⟨_, z.2⟩))) hp, mapOf_upper 𝔅 L z v₀ hp, hγ, perOf_of hO, covOf_of hO, sgn_false, neg_one_mul]
  rfl

open Classical in
/-- **A free puncture.** -/
theorem limEnd_free (z : FreePunct B) {O : orbits H} (hO : B.orbit z.1 = some O) {γ : EmbeddedLoop E Q} (hγ : L.γ z.1 = γ.1) :
    ∃ C, LimEnd B (𝔅.chart z.1) L.emb O.1 γ.1 (decide (z.1 ∈ B.pos)) ((ZSp.par v₀).2 z).1 ((ZSp.par v₀).2 z).2 C
      (evP (N := N) (δ := δ.wt (B.orbit z.1)) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _) (freeH 𝔅 L hB z v₀)) := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_evP (N := N) (δ := δ.wt (B.orbit z.1)) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)
  refine ⟨_, fun p hp => ?_, mul_nonneg hC (norm_nonneg _), fun p hp => h1 _ p hp, fun ε hε => tail_evP _ hε⟩
  have hz : z.1 ∈ B.punct := z.2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  rw [read_center hv (Or.inl hz) hp, mapOf_free 𝔅 L hB z v₀ hp, frStd, hγ, frPer, frCov, perOf_of hO, covOf_of hO]
  by_cases h : z.1 ∈ B.pos
  · rw [if_pos h, if_pos h, decide_eq_true h, sgn_true, one_mul]; rfl
  · rw [if_neg h, if_neg h, decide_eq_false h, sgn_false, neg_one_mul]; rfl

end Limit

/-! ## 2. Twists -/

/-- **The twists belonging to converging directions.** -/
theorem exists_twist {ι : Type*} {l : Filter ι} {d : ι → ℂ} {ϑ₀ : ℝ} (h1 : ∀ᶠ i in l, ‖d i‖ = 1) (h2 : Tendsto d l (𝓝 (Complex.exp (-2 * Real.pi * ϑ₀ * Complex.I)))) :
    ∃ ϑ : ι → ℝ, Tendsto ϑ l (𝓝 ϑ₀) ∧ ∀ᶠ i in l, d i = Complex.exp (-2 * Real.pi * ϑ i * Complex.I) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  set w : ι → ℂ := fun i => d i * Complex.exp (2 * Real.pi * ϑ₀ * Complex.I) with hw
  have e0 : Complex.exp (-2 * Real.pi * ϑ₀ * Complex.I) * Complex.exp (2 * Real.pi * ϑ₀ * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (-2 * Real.pi * ϑ₀ * Complex.I + 2 * Real.pi * ϑ₀ * Complex.I : ℂ) = 0 by ring, Complex.exp_zero]
  have h3 : Tendsto w l (𝓝 1) := by rw [← e0]; exact h2.mul_const _
  have h4 : Tendsto (fun i => Complex.arg (w i)) l (𝓝 0) := by
    have h5 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp h3
    rwa [Complex.arg_one] at h5
  refine ⟨fun i => ϑ₀ - Complex.arg (w i) / (2 * Real.pi), by simpa using tendsto_const_nhds.sub (h4.div_const (2 * Real.pi)), ?_⟩
  filter_upwards [h1] with i hi
  have h5 : ‖w i‖ = 1 := by
    rw [hw]; simp only [norm_mul, hi, one_mul]
    rw [show (2 * Real.pi * ϑ₀ * Complex.I : ℂ) = ((2 * Real.pi * ϑ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h6 : w i = Complex.exp (Complex.arg (w i) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (w i)
    rw [h5, Complex.ofReal_one, one_mul] at this; exact this.symm
  have h7 : d i = w i * Complex.exp (-2 * Real.pi * ϑ₀ * Complex.I) := by
    rw [hw]; simp only [mul_assoc]; rw [← Complex.exp_add]; simp
  rw [h7, h6, ← Complex.exp_add, ← h6]
  congr 1; push_cast; field_simp; ring

/-! ## 3. The coordinates -/

namespace DomRep

variable {𝒰 : Ultrafilter ℕ} {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P₁ F₀}
  (R : DomRep Λ 𝓕) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
  (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
  (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
  {A : ℝ} (hA : ∀ᶠ i in (𝒰 : Filter ℕ), (NodedSurface.sigma (Z i)).surfaceIntegral (pullOm H.om (Bn i).u) ≤ A)
  [CompactSpace Q] (hn : 2 ≤ n) (L : BaseLoops B N) {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝓕.𝔅 L v₀)
include h𝒰 hBn hh₀ hh hA hn hv

/-- **The coordinates of the `B_n` at a free puncture.** -/
theorem exists_free_coords (z : FreePunct B) : ∃ (c : ℕ → ℝ × ℝ) (h : ℕ → (frSc N δ B z.1) 0), Tendsto c 𝒰 (𝓝 ((ZSp.par v₀).2 z)) ∧ Tendsto h 𝒰 (𝓝 (freeH 𝓕.𝔅 L hB z v₀)) ∧
    ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, 0 ≤ p.1 → R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z.1) p) = frStd L z.1 (c i) p + halfP (h i) (upP p) := by
  classical
  have hz : z.1 ∈ B.punct := z.2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  have hz' : z.1 ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inl hz
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 fun h' => (hB.orbit_none _).1 h' hz
  obtain ⟨γ, hγ, hγe⟩ := L.mem _ O hO
  obtain ⟨C, hE⟩ := limEnd_free hv z hO hγe
  obtain ⟨B', -, h1⟩ := R.exists_near_end h𝒰 hB hBn hh₀ hh hA L.smooth hγ hn L.embedding.injective hz hO hE
  have hadm : IsAdmissibleWeight J O.1 (δ.wt (B.orbit z.1) 0) := by rw [hO]; exact (δ.δ 0).admissible O
  obtain ⟨ρ, hρ, h2⟩ := exists_end_of_holomorphic (J := J) hn O.2 hγ L.smooth L.embedding L.immersion hadm ((δ.δ 0).lt _) (decide (z.1 ∈ B.pos)) B'
  obtain ⟨S₀, -, h3⟩ := h1 ρ hρ
  have hloop : ContDiff ℝ ∞ (loopR (L.emb ∘ γ.1)) := (L.smooth.comp γ.2.smooth).contDiff
  have hc0 : ∀ i, (R.cc i).at' z.1 = 0 := fun i => dif_neg fun h => disjoint_left.1 hB.free_nodal (z.2.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 h)
  have hX := halfEv_pos N (δ.wt (B.orbit z.1)) (δ.wt_pos _).le (δ.wt_mono _) (𝒰 : Filter ℕ)
  obtain ⟨c, m, h, hc, hm, hh', h4⟩ := h2 hX (S₀ := max S₀ 0) (a := fun i => R.cylA i z.1) (u := fun i => R.cylU i z.1)
    (w := fun i p => R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z.1) p)) (c₀ := ((ZSp.par v₀).2 z).1) (m₀ := ((ZSp.par v₀).2 z).2) (h₀ := freeH 𝓕.𝔅 L hB z v₀) (by
      filter_upwards [h3] with i hi
      refine ⟨?_, fun p hp => R.readS_strip hB.isShape hz' L.emb i ((le_max_right _ _).trans hp.le)⟩
      have h5 := hi (hc0 i)
      have e : cylI ((max S₀ 0 : ℝ) : WithBot ℝ) ⊤ = Ioi (max S₀ 0) := by
        have := cylI_cylTop_not not_false (max S₀ 0) 0
        rwa [show cylTop False (max S₀ 0) 0 = ⊤ from if_neg not_false] at this
      rw [e]
      exact h5.mono (Ioi_subset_Ioi (le_max_left _ _)))
    (R.locTendsto_strip h𝒰 hB hBn hh₀ hh L.smooth hz' hX (contDiff_stdEnd hloop _ _ _ _) (stdEnd_per_one (loopR_per _) _ _ _ _) hE.read)
  refine ⟨fun i => (c i, m i), h, hc.prodMk_nhds hm, hh', ?_⟩
  filter_upwards [h4] with i hi p hp
  rw [hi p hp, frStd, hγe, frPer, frCov, perOf_of hO, covOf_of hO]
  by_cases h : z.1 ∈ B.pos
  · rw [if_pos h, if_pos h, decide_eq_true h, sgn_true, one_mul]; rfl
  · rw [if_neg h, if_neg h, decide_eq_false h, sgn_false, neg_one_mul]; rfl

/-- **The coordinates of the `B_n` at an interface.** The directions of the parameters `c_n` are `e^{-2πiϑ_n}`, with `ϑ_n → ϑ`; for `c_n = 0` the maps have the same limit along the rays `t = 0` and `t = ϑ_n`. -/
theorem exists_iface_coords {k : I} {x : General.nodalPts (X k)} (hx : B.IsIface (inc X k x.1) (inc X k (partner x).1)) {ϑ : ℕ → ℝ} (hϑ : Tendsto ϑ 𝒰 (𝓝 ((ZSp.par v₀).1 ⟨(_, _), hx⟩).2.2.2))
    (hd : ∀ᶠ i in 𝒰, (R.cc i k).at' x = ‖(R.cc i k).at' x‖ * Complex.exp (-2 * Real.pi * ϑ i * Complex.I))
    (hq : ∀ᶠ i in 𝒰, (R.cc i k).at' x = 0 → ∃ q, Tendsto (fun s : ℝ => R.cylU i (inc X k x.1) (s, 0)) atTop (𝓝 q) ∧ Tendsto (fun s : ℝ => R.cylU i (inc X k (partner x).1) (s, ϑ i)) atTop (𝓝 q))
    {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (P' : ℕ → W4) (h : ℕ → (WeightedOrbit.sc (ifaceOrb δ L hB ⟨(_, _), hx⟩)) 0), Tendsto P' 𝒰 (𝓝 ((ZSp.par v₀).1 ⟨(_, _), hx⟩)) ∧ Tendsto h 𝒰 (𝓝 (ifaceH 𝓕.𝔅 L hB ⟨(_, _), hx⟩ v₀)) ∧
      ∀ᶠ i in 𝒰, IsIfaceVal β (ifaceOrb δ L hB ⟨(_, _), hx⟩) (L.emb ∘ L.γ (inc X k x.1)) (Λ.par i (ifaceIdx hB ⟨(_, _), hx⟩)) (P' i) (h i) (fun ζ => R.readS L.emb i ((𝓕.𝔅.chart (inc X k x.1)).symm ζ))
          (fun ζ => R.readS L.emb i ((𝓕.𝔅.chart (inc X k (partner x).1)).symm ζ)) ∧ (P' i).2.2.2 = ϑ i ∧
        (R.cc i k).at' x = gluingConst (parGl (perOf B (inc X k x.1)) (Λ.par i (ifaceIdx hB ⟨(_, _), hx⟩), P' i)) := by
  set z := inc X k x.1 with hzdef
  set z' := inc X k (partner x).1 with hzdef'
  set w : IfacePair B := ⟨(z, z'), hx⟩ with hw
  set r : ℕ → ℝ := fun i => Λ.par i (ifaceIdx hB w) with hr
  set l : ℕ → ℝ := fun i => -Real.log ‖(R.cc i k).at' x‖ / (2 * Real.pi) with hl
  have hπ := Real.pi_pos
  have hz : z ∈ B.punct := Or.inl (Or.inr ⟨_, hx⟩)
  have hz' : z' ∈ B.punct := Or.inr (Or.inr ⟨_, hx⟩)
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 fun h' => (hB.orbit_none _).1 h' hz
  obtain ⟨γ, hγ, hγe⟩ := L.mem _ O hO
  obtain ⟨C, hE⟩ := limEnd_lower hv w hO hγe
  obtain ⟨C', hE'⟩ := limEnd_upper hv w hO hγe
  obtain ⟨B', -, h1⟩ := R.exists_near_iface h𝒰 hB hBn hh₀ hh hA L.smooth hγ hn L.embedding.injective hx hO hE hE'
  set o := ifaceOrb δ L hB w with ho
  have hoT : o.T = O.1.T := perOf_of hO
  have hok : o.k = O.1.k := covOf_of hO
  have hadm : IsAdmissibleWeight J O.1 (o.δ 0) := by
    change IsAdmissibleWeight J O.1 (δ.wt (B.orbit z) 0)
    rw [hO]; exact (δ.δ 0).admissible O
  have hloop : ContDiff ℝ ∞ (loopR (L.emb ∘ γ.1)) := (L.smooth.comp γ.2.smooth).contDiff
  obtain ⟨ρ, hρ, h2⟩ := exists_neck_of_holomorphic (J := J) hn O.2 hγ L.smooth L.embedding L.immersion hβ (o := o) hoT hok hadm ((δ.δ 0).lt _) B'
  obtain ⟨S₀, hS₀, h3⟩ := h1 ρ hρ
  -- the parameters
  have hr0 : ∀ᶠ i in (𝒰 : Filter ℕ), 0 ≤ r i ∧ (r i = 0 ↔ (R.cc i k).at' x = 0) ∧ (r i ≠ 0 → expProfile (r i) = Λ.s (B.floor z') i - Λ.s (B.floor z) i) := by
    filter_upwards [Λ.eventually_par, R.iface hx] with i h4 h5
    obtain ⟨a1, a2, a3⟩ := h4 (ifaceIdx hB w)
    refine ⟨a1, a2.trans ((not_congr h5.symm).trans not_not), fun h => ?_⟩
    rw [a3 h, hx.2]; rfl
  have hcl : ∀ᶠ i in (𝒰 : Filter ℕ), (R.cc i k).at' x ≠ 0 → (R.cc i k).at' x = expPolar (l i, ϑ i) := by
    filter_upwards [hd] with i h4 h5
    have h6 : 0 < ‖(R.cc i k).at' x‖ := norm_pos_iff.2 h5
    have h7 : (‖(R.cc i k).at' x‖ : ℂ) = Complex.exp ((-2 * Real.pi * l i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]; congr 1
      rw [show -2 * Real.pi * l i = Real.log ‖(R.cc i k).at' x‖ by simp only [hl]; field_simp, Real.exp_log h6]
    rw [h4, h7, ← Complex.exp_add, expPolar]
    congr 1; push_cast; ring
  have hlong : ∀ ℓ, ∀ᶠ i in (𝒰 : Filter ℕ), (R.cc i k).at' x ≠ 0 → ℓ < l i := fun ℓ => by
    filter_upwards [(R.at_lim k x).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < Real.exp (-2 * Real.pi * ℓ) by rw [norm_zero]; exact Real.exp_pos _)), hcl] with i h4 h5 h6
    rw [h5 h6, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h4
    change -2 * Real.pi * l i < _ at h4
    nlinarith
  have hpos : ∀ᶠ i in (𝒰 : Filter ℕ), 0 < r i → (R.cc i k).at' x ≠ 0 := hr0.mono fun i h4 h5 h6 => h5.ne' (h4.2.1.2 h6)
  have rx : ∀ i (p : ℝ × ℝ), 0 ≤ p.1 → R.readS L.emb i ((𝓕.𝔅.chart z).symm (expPolar p)) = (R.cylA i z p, L.emb (R.cylU i z p)) := fun i p hp => R.readS_strip hB.isShape (Or.inl hz) L.emb i hp
  have ry : ∀ i (p : ℝ × ℝ), 0 ≤ p.1 → R.readS L.emb i ((𝓕.𝔅.chart z').symm (expPolar p)) = (R.cylA i z' p, L.emb (R.cylU i z' p)) := fun i p hp => R.readS_strip hB.isShape (Or.inl hz') L.emb i hp
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have hrlim : Tendsto r 𝒰 (𝓝 0) := tendsto_pi_nhds.1 Λ.tendsto_par (ifaceIdx hB w)
  obtain ⟨P', h, hP', hh', h4⟩ := h2 (l := (𝒰 : Filter ℕ)) (S₀ := S₀) (a := fun i => R.cylA i z) (u := fun i => R.cylU i z) (a' := fun i => R.cylA i z') (u' := fun i => R.cylU i z') (r := r) (R := l) (ϑ := ϑ)
    (vx := fun i ζ => R.readS L.emb i ((𝓕.𝔅.chart z).symm ζ)) (vy := fun i ζ => R.readS L.emb i ((𝓕.𝔅.chart z').symm ζ)) (P₀ := (ZSp.par v₀).1 w) (h₀ := ifaceH 𝓕.𝔅 L hB w v₀)
    (hr0.mono fun i h => h.1) hrlim hϑ (fun ℓ => by filter_upwards [hlong ℓ, hpos] with i a b c using a (b c))
    (by
      filter_upwards [h3, hr0, hcl] with i b1 b2 b3
      refine ⟨?_, fun p hp _ => rx i p (hS₀.le.trans hp.le)⟩
      by_cases h : 0 < r i
      · rw [cylI_cylTop_of h]; exact b1.1 _ _ (b3 fun h0 => h.ne' (b2.2.1.2 h0))
      · rw [cylI_cylTop_not h]; exact (b1.2 (b2.2.1.1 (le_antisymm (not_lt.1 h) b2.1))).1)
    (by
      filter_upwards [h3, hr0] with i b1 b2 h0
      have e : cylI (S₀ : WithBot ℝ) ⊤ = Ioi S₀ := by
        have := cylI_cylTop_not not_false S₀ 0
        rwa [show cylTop False S₀ 0 = ⊤ from if_neg not_false] at this
      rw [e]
      exact ⟨(b1.2 (b2.2.1.1 h0)).2, fun p hp => ry i p (hS₀.le.trans hp.le)⟩)
    (by
      filter_upwards [R.eventually_strip_rev hB.isShape, hr0, hcl] with i b1 b2 b3 h0 p hp hp'
      have h5 := b1 k x (l i) (ϑ i) (b3 fun h => h0.ne' (b2.2.1.2 h)) p hp hp'
      rw [rx i p hp.le, ry i (l i - p.1, ϑ i - p.2) (sub_nonneg.2 hp'.le), R.cylA_rev h5, R.cylU_rev h5, b2.2.2 h0.ne']
      rfl)
    (by
      filter_upwards [hq, hr0] with i b1 b2 h0 cx cy m M l1 l2
      obtain ⟨q, q1, q2⟩ := b1 (b2.2.1.1 h0)
      have g1 : L.emb q = loopR (L.emb ∘ γ.1) m := by
        have a1 := (continuous_snd.tendsto _).comp (l1 0)
        have a2 : Tendsto (fun s : ℝ => L.emb (R.cylU i z (s, 0)) - loopR (L.emb ∘ γ.1) m) atTop (𝓝 0) := by
          refine a1.congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          change (R.readS L.emb i ((𝓕.𝔅.chart z).symm (expPolar (s, 0)))).2 - loopR (L.emb ∘ γ.1) ((o.k : ℤ) * (0 : ℝ) + m) = _
          rw [rx i (s, 0) hs, mul_zero, zero_add]
        exact sub_eq_zero.1 (tendsto_nhds_unique (((L.embedding.continuous.tendsto q).comp q1).sub_const _) a2)
      have g2 : L.emb q = loopR (L.emb ∘ γ.1) ((-(o.k : ℤ) : ℤ) * ϑ i + M) := by
        have a1 := (continuous_snd.tendsto _).comp (l2 (ϑ i))
        have a2 : Tendsto (fun s : ℝ => L.emb (R.cylU i z' (s, ϑ i)) - loopR (L.emb ∘ γ.1) ((-(o.k : ℤ) : ℤ) * ϑ i + M)) atTop (𝓝 0) := by
          refine a1.congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          change (R.readS L.emb i ((𝓕.𝔅.chart z').symm (expPolar (s, ϑ i)))).2 - loopR (L.emb ∘ γ.1) ((-(o.k : ℤ) : ℤ) * ϑ i + M) = _
          rw [ry i (s, ϑ i) hs]
        exact sub_eq_zero.1 (tendsto_nhds_unique (((L.embedding.continuous.tendsto q).comp q2).sub_const _) a2)
      have g3 := hinj (g2.symm.trans g1)
      obtain ⟨n', hn'⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 (show (((-(o.k : ℤ) : ℤ) * ϑ i + M - m : ℝ) : AddCircle (1 : ℝ)) = 0 by rw [AddCircle.coe_sub, g3, sub_self])
      refine ⟨n', ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hn'
      push_cast at hn' ⊢
      linarith)
    (by
      have h5 := R.locTendsto_strip h𝒰 hB hBn hh₀ hh L.smooth (Or.inl hz) (halfEv_pos N o.δ o.δ_pos.le o.δ_mono (𝒰 : Filter ℕ)) (contDiff_stdEnd hloop _ _ _ _) (stdEnd_per_one (loopR_per _) _ _ _ _) hE.read
      rw [sgn_true, one_mul, ← hoT, show sgnK true O.1.k = (o.k : ℤ) by rw [hok]; rfl] at h5
      exact h5)
    (by
      have h5 := R.locTendsto_strip h𝒰 hB hBn hh₀ hh L.smooth (Or.inl hz') (halfEv_neg N o.δ o.δ_pos.le o.δ_mono (𝒰 : Filter ℕ)) (contDiff_stdEnd hloop _ _ _ _) (stdEnd_per_one (loopR_per _) _ _ _ _) hE'.read
      rw [sgn_false, neg_one_mul, ← hoT, show sgnK false O.1.k = -(o.k : ℤ) by rw [hok]; rfl] at h5
      exact h5)
  refine ⟨P', h, hP', hh', ?_⟩
  filter_upwards [h4, hr0, hcl, hpos, hlong 0] with i ⟨b1, b2, b3⟩ b4 b5 b6 b7
  refine ⟨by rw [hγe]; exact b1, b2, ?_⟩
  rcases b4.1.eq_or_lt with h0 | h0
  · rw [b4.2.1.1 h0.symm]
    change _ = gluingConst (parGl _ (r i, P' i))
    rw [← h0, parGl, orbitGluing_zero, gluingConst_zero]
  · obtain ⟨-, c2, m, c3⟩ := b3 h0
    have c4 : parGl o.T (r i, P' i) ≠ 0 := fun h => by
      rw [h, glLength, norm_zero, expProfile, inv_zero, Real.exp_zero] at c2
      have := b7 (b6 h0)
      have := Real.one_lt_exp_iff.2 one_pos
      linarith
    change _ = gluingConst (parGl o.T (r i, P' i))
    rw [gluingConst_eq c4, c2, c3, expPolar_add_int]
    exact b5 (b6 h0)

end DomRep

end SFT
