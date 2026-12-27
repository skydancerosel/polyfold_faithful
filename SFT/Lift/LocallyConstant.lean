import SFT.Lift.ChartMarkers
import SFT.Building.CoreSmoothUnique
import GWMemoir.General.TopologyPolyfold

/-!
# The transports of the decorations are locally constant along the transitions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 17; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definition 17.8.1.
Let `X`, `X'` be charts at buildings `α₀`, `α₀'` and `Φ_t : Ψ(p(t)) → Ψ'(p'(t))` a core-smooth family of isomorphisms. The bijections `T'_{p'(t)}⁻¹ ∘ (Φ_t)_* ∘ T_{p(t)}` of the classes of
decorations of `α₀` with those of `α₀'` do not change near `t₀`: the punctures correspond by lifts `F(θ(t), ·)` which are smooth, the rays move continuously, and only finitely many rays at a puncture have
the limit at the base point.

* `Building.DecoMap.map_eq_map_iff`: equality of images under two maps of decorations.
* `ChartData.ray_rigid`: the rays with the limit at the base point are isolated.
* `ChartData.exists_dirFamily`: the punctures and the derivatives along a core-smooth family.
* **`ChartData.SmoothFamilyAt.eventually_transport`**: the local constancy for core-smooth families. **`ChartData.IsSmoothGerm.eventually_transport`**: the same for germs of transitions.
* **`ChartData.eventually_carries`**: the same on the space of transitions `M(Ψ, Ψ')` of the polyfold structure.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface
open GroupoidStr (TransitionSet)

/-! ## 1. Equality of images -/

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {k : ℕ} {δ : OrbitsStar H → ℝ} {bp : orbits H → Q} {α α' β : Building H k δ}

/-- **Two classes have the same image** under maps of decorations `F` and `G` if and only if the images of the lists agree, and at corresponding punctures the images of the rays. -/
theorem DecoMap.map_eq_map_iff (F : DecoMap bp α β) (G : DecoMap bp α' β) {d : NumDeco bp α} {d' : NumDeco bp α'} : F.map d.cls = G.map d'.cls ↔
    d.N.map F.f = d'.N.map G.f ∧ d.P.map F.f = d'.P.map G.f ∧ d.M.map F.f = d'.M.map G.f ∧
      ∀ x x', α.IsFree x → α'.IsFree x' → F.f x = G.f x' → ∃ r : ℝ, 0 < r ∧ F.L x (d.ray x) = r • G.L x' (d'.ray x') := by
  obtain ⟨e, he⟩ := F.exists_rel d
  rw [F.map_mk_iff.2 he, eq_comm, G.map_mk_iff]
  constructor
  · intro h
    refine ⟨he.1.symm.trans h.1, he.2.1.symm.trans h.2.1, he.2.2.1.symm.trans h.2.2.1, fun x x' hx hx' hxx => ?_⟩
    obtain ⟨r, hr, e1⟩ := he.2.2.2 x hx
    obtain ⟨s, hs, e2⟩ := h.2.2.2 x' hx'
    refine ⟨r⁻¹ * s, mul_pos (inv_pos.2 hr) hs, ?_⟩
    rw [mul_smul, ← e2, ← hxx, e1, inv_smul_smul₀ hr.ne']
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨he.1.trans h1, he.2.1.trans h2, he.2.2.1.trans h3, fun x' hx' => ?_⟩
    obtain ⟨x, hx, hxx⟩ := F.exists_isFree (G.isFree hx')
    obtain ⟨r, hr, e1⟩ := he.2.2.2 x hx
    obtain ⟨s, hs, e2⟩ := h4 x x' hx hx' hxx
    exact ⟨r * s, mul_pos hr hs, by rw [← hxx, e1, e2, mul_smul]⟩

theorem list_map_eq_of_forall {S S' R R' : Type} {f : S → R} {g : S' → R} {f' : S → R'} {g' : S' → R'} {l : List S} {l' : List S'} (h : ∀ a ∈ l, ∀ b ∈ l', f a = g b → f' a = g' b)
    (e : l.map f = l'.map g) : l.map f' = l'.map g' := by
  induction l generalizing l' with
  | nil => rw [List.map_eq_nil_iff.1 e.symm]; rfl
  | cons a l ih =>
    cases l' with
    | nil => simp at e
    | cons b l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at e
      rw [List.map_cons, List.map_cons, h a List.mem_cons_self b List.mem_cons_self e.1,
        ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) e.2]

end Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The derivative in the second variable depends continuously on the first. -/
theorem continuousAt_mfderiv_snd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {g : W × M → ℂ} {w₀ : W} {x : M}
    (hg : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ g (w₀, x)) :
    ContinuousAt (Y := E2 →L[ℝ] ℂ) (fun w => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => g (w, y)) x) w₀ := by
  have h1 := ContMDiffAt.mfderiv (x₀ := w₀) (fun (w : W) (y : M) => g (w, y)) (fun _ => x) (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, W)) (n := ∞) (m := 0) hg contMDiffAt_const (by simp)
  have h2 := h1.continuousAt
  refine h2.congr (Eventually.of_forall fun w => ?_)
  refine (inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (fun _ : W => x) (fun w => g (w, x)) _ (mem_chart_source E2 x) (mem_univ _)).trans ?_
  have h3 : (tangentBundleCore 𝓘(ℝ, E2) M).coordChange (achart E2 x) (achart E2 x) x = ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := x) (z := x) (v := v) (by simp)
  ext v
  simp only [h3]
  simp
  rfl

namespace ChartData

variable {X X' : ChartData δ}

/-! ## 2. The rays with a given limit are isolated -/

/-- **The rays with the limit at a given point are isolated**: if the limit along `u₀` is `q`, then every ray near `u₀` with the limit `q` is the ray of `u₀`. -/
theorem ray_rigid [CompactSpace Q] (z : FreePunct X.B) {P : orbits H} (hP : X.B.orbit z.1 = some P) {q : Q} {u₀ : E2} (hu : u₀ ≠ 0) (h₀ : (bld X.hB).dom.IsDirLimit (bld X.hB).data.u z.1 u₀ q) :
    ∀ᶠ ζ in 𝓝 ((NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1) z.1 u₀), ∀ u : E2, (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1) z.1 u = ζ →
      (bld X.hB).dom.IsDirLimit (bld X.hB).data.u z.1 u q → ∃ r : ℝ, 0 < r ∧ u = r • u₀ := by
  have hφ := chart_hol (𝔅 := X.𝓕.𝔅) z.1
  obtain ⟨γ, -, h⟩ := exists_dirForm z hP
  obtain ⟨r₀, hr₀, θ₀, e₀⟩ := hφ.exists_dir hu
  set A := (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1) z.1 u₀ with hA
  have hA0 : A ≠ 0 := by rw [e₀]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr₀.ne') (Complex.exp_ne_zero _)
  have hκ : (0 : ℝ) < P.1.k := Nat.cast_pos.2 (by have := P.1.one_le; omega)
  have hπ := Real.pi_pos
  have h1 : Tendsto (fun ζ : ℂ => ζ / A) (𝓝 A) (𝓝 1) := by
    have := (continuous_id.div_const A).tendsto A
    rwa [id, div_self hA0] at this
  have h2 : Tendsto (fun ζ : ℂ => Complex.arg (ζ / A)) (𝓝 A) (𝓝 0) := by
    have := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1
    rwa [Complex.arg_one] at this
  have h3 : ∀ᶠ ζ in 𝓝 A, |Complex.arg (ζ / A)| < 2 * Real.pi / P.1.k := by
    have := h2.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h3, h1.eventually (isOpen_ne.mem_nhds one_ne_zero)] with ζ g1 g2 u hu1 hu2
  set τ := Complex.arg (ζ / A) with hτ
  have g3 : ζ = ((‖ζ / A‖ * r₀ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((θ₀ - τ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    have g4 : ζ = ‖ζ / A‖ * Complex.exp (τ * Complex.I) * A := by rw [hτ, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hA0]
    have g5 : Complex.exp (-2 * Real.pi * ((θ₀ - τ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = Complex.exp (τ * Complex.I) * Complex.exp (-2 * Real.pi * θ₀ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
      push_cast; field_simp; ring
    rw [g5]
    refine g4.trans ?_
    rw [e₀]; push_cast; ring
  have k1 := (h u _ _ (mul_pos (norm_pos_iff.2 g2) hr₀) (hu1.trans g3) q).1.1 hu2
  have k2 := (h u₀ r₀ θ₀ hr₀ e₀ q).1.1 h₀
  obtain ⟨m, hm⟩ := circle_eq_iff.1 (γ.2.inj (k1.symm.trans k2))
  -- the integer is `0`
  have hε : |X.sgnAt z| = 1 := by rcases X.isEndSign_sgnAt z with h | h <;> rw [h] <;> norm_num
  have k3 : (m : ℝ) = -(X.sgnAt z * P.1.k * (τ / (2 * Real.pi))) := by linarith
  have k4 : |(m : ℝ)| < 1 := by
    rw [k3, abs_neg, abs_mul, abs_mul, hε, one_mul, abs_of_pos hκ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [lt_div_iff₀ hκ] at g1
    rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
  have k5 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast k4)
  have hε0 : X.sgnAt z ≠ 0 := fun h => by rw [h, abs_zero] at hε; exact zero_ne_one hε
  have k6 : τ = 0 := by
    rw [k5, Int.cast_zero, eq_comm, neg_eq_zero, mul_eq_zero, div_eq_zero_iff] at k3
    rcases k3 with k | k | k
    · exact (mul_ne_zero hε0 hκ.ne' k).elim
    · exact k
    · exact absurd k (by positivity)
  refine ⟨‖ζ / A‖, norm_pos_iff.2 g2, hφ.dφ_injective ?_⟩
  refine (hu1.trans g3).trans ?_
  rw [map_smul, ← hA, k6, e₀, Complex.real_smul]
  push_cast; simp only [zero_div, sub_zero]; ring

/-! ## 3. The punctures and the derivatives along a family -/

theorem special_notMem {x : (NodedSurface.sigma X.Y).S} (hx : x ∈ X.B.neg ∪ X.B.mark ∪ X.B.pos) : x.2 ∉ nodalPts (X.Y x.1) := fun h =>
  Set.disjoint_left.1 X.hB.free_nodal hx (mem_nodalPts_sigma.2 h)

theorem exists_special {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) {x : (NodedSurface.sigma X.Y).S} (hx : x ∈ X.B.neg ∪ X.B.mark ∪ X.B.pos) :
    ∃ x' ∈ X'.B.neg ∪ X'.B.mark ∪ X'.B.pos, Φ.φ.φ (pr p x) = pr p' x' := by
  have h1 : ∀ {A : Set (NodedSurface.sigma X.Y).S} {A' : Set (NodedSurface.sigma X'.Y).S}, Φ.φ.φ '' (pr p '' A) = pr p' '' A' → x ∈ A → ∃ x' ∈ A', Φ.φ.φ (pr p x) = pr p' x' := fun h hx => by
    have := mem_image_of_mem Φ.φ.φ (mem_image_of_mem (pr p) hx)
    obtain ⟨x', h1, h2⟩ := (Set.ext_iff.1 h _).1 this
    exact ⟨x', h1, h2.symm⟩
  rcases hx with (h | h) | h
  · obtain ⟨x', h2, h3⟩ := h1 Φ.neg h; exact ⟨x', Or.inl (Or.inl h2), h3⟩
  · obtain ⟨x', h2, h3⟩ := h1 Φ.mark h; exact ⟨x', Or.inl (Or.inr h2), h3⟩
  · obtain ⟨x', h2, h3⟩ := h1 Φ.pos h; exact ⟨x', Or.inr h2, h3⟩

/-- The values of a lift on the pieces, on the surfaces. -/
theorem lift_spec {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} {Φ : Building.Iso (glued p hp) (glued p' hp')} {c : X.I} {c' : X'.I} (h : MapsPiece Φ c c') {z : (X.Y c).S} {w : (X'.Y c').S}
    (h1 : w ∈ (X'.disks c').dom (gpar p' c').toPlumbing) (h2 : pj p' c' w = pieceMap Φ c c' (pj p c z)) :
    (⟨c', w⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p'.1) ∧ Φ.φ.φ (pr p ⟨c, z⟩) = pr p' ⟨c', w⟩ :=
  ⟨(mem_dom_piece hp').2 h1, h.eq_iff.1 h2.symm⟩

section Family

variable {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W} {t₀ : T}
  {p : T → X.Sp 0} {p' : T → X'.Sp 0} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}

/-- **The punctures and marked points along a core-smooth family**: if `Φ_t[x] = [x']` for `t = t₀`, then for all `t` near `t₀`; and there are linear maps `A_t`, continuous at `t₀`, such that `A_t v` is the vector at `x'`,
in the holomorphic coordinate at `x'`, which corresponds to `v` under `Φ_t`. -/
theorem SmoothFamilyAt.exists_dirFamily (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (hθ : ContinuousAt θ t₀) {x : (NodedSurface.sigma X.Y).S} {x' : (NodedSurface.sigma X'.Y).S}
    (hx : x ∈ X.B.neg ∪ X.B.mark ∪ X.B.pos) (hx' : x' ∈ X'.B.neg ∪ X'.B.mark ∪ X'.B.pos) (e₀ : (Φ t₀).φ.φ (pr (p t₀) x) = pr (p' t₀) x') :
    (∀ᶠ t in 𝓝 t₀, (Φ t).φ.φ (pr (p t) x) = pr (p' t) x') ∧ ∃ A : T → E2 →L[ℝ] ℂ, ContinuousAt A t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v w, (Φ t).φ.D (pr (p t) x) (prD (p t) x v) = prD (p' t) x' w → A t v = (NodedSurface.sigma X'.Y).dφ (X'.𝓕.𝔅.chart x') x' w := by
  obtain ⟨e, h1, h2⟩ := smoothFamilyAt_iff.1 h
  obtain ⟨c, y⟩ := x
  have hdom : ∀ t, y ∈ (X.disks c).dom (gpar (p t) c).toPlumbing := fun t => (mem_dom_piece (hp t)).1 (free_mem_dom (p t) hx)
  obtain ⟨F, a1, a2, a3⟩ := (h2 c).lifts y (hdom t₀) (special_notMem hx)
  -- the lift on the surface
  let G : W × (X.Y c).S → (NodedSurface.sigma X'.Y).S := fun q => ⟨e c, F q⟩
  have hG : ∀ᶠ q in 𝓝 (t₀, y), G (θ q.1, q.2) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' q.1).1) ∧ isoRel Φ q.1 ⟨c, q.2⟩ (G (θ q.1, q.2)) := by
    filter_upwards [a3, (continuousAt_fst (p := (t₀, y))).eventually h1] with q b1 b2
    exact lift_spec (b2 c) b1.1 b1.2
  have hs : ∀ᶠ t in 𝓝 t₀, ∀ᶠ z in 𝓝 y, G (θ t, z) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t).1) ∧ isoRel Φ t ⟨c, z⟩ (G (θ t, z)) := by
    rw [nhds_prod_eq] at hG; exact hG.curry
  have hcore : ∀ (t : T) {w x'' : (NodedSurface.sigma X'.Y).S}, x'' ∈ X'.B.neg ∪ X'.B.mark ∪ X'.B.pos → w ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t).1) → pr (p' t) w = pr (p' t) x'' → w = x'' := fun t w x'' k1 k2 k3 =>
    (MultiDisks.eq_of_proj_eq (X'.𝓕.agrees_parO (p' t)) (free_mem_core (p' t) k1) k2 k3.symm).symm
  have hG0 : G (θ t₀, y) = x' := by
    obtain ⟨b1, b2⟩ := hs.self_of_nhds.self_of_nhds
    exact hcore t₀ hx' b1 (b2.symm.trans e₀)
  have hFc : ContinuousAt F (θ t₀, y) := a1.self_of_nhds.continuousAt
  have hGc : ContinuousAt (fun t => G (θ t, y)) t₀ :=
    (continuous_sigmaMk (σ := fun c => (X'.Y c).S) (i := e c)).continuousAt.comp (ContinuousAt.comp (g := F) (f := fun t => (θ t, y)) hFc (hθ.prodMk continuousAt_const))
  -- the points do not move
  have hG1 : ∀ᶠ t in 𝓝 t₀, G (θ t, y) = x' := by
    have hfin : ((X'.B.neg ∪ X'.B.mark ∪ X'.B.pos) \ {x'}).Finite := ((X'.hB.finite_neg.union X'.hB.finite_mark).union X'.hB.finite_pos).subset sdiff_subset
    have hn : ((X'.B.neg ∪ X'.B.mark ∪ X'.B.pos) \ {x'})ᶜ ∈ 𝓝 (G (θ t₀, y)) := hfin.isClosed.isOpen_compl.mem_nhds (by rw [hG0]; exact fun h => h.2 rfl)
    filter_upwards [hGc.eventually hn, hs] with t b1 b2
    obtain ⟨b3, b4⟩ := b2.self_of_nhds
    obtain ⟨x'', b5, b6⟩ := exists_special (Φ t) hx
    have b7 := hcore t b5 b3 (b4.symm.trans b6)
    by_contra h
    exact b1 ⟨by rw [b7]; exact b5, h⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hG1, hs] with t b1 b2
    rw [← b1]; exact b2.self_of_nhds.2
  · set ψ := X'.𝓕.𝔅.chart x' with hψ
    have hφ := chart_hol (𝔅 := X'.𝓕.𝔅) x'
    have : Nonempty (NodedSurface.sigma X'.Y).S := ⟨x'⟩
    have hψs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ ψ x' := hφ.holChart.smooth _ hφ.1
    have hGs : ∀ᶠ q in 𝓝 (θ t₀, y), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q := a1.mono fun q hq =>
      (contMDiff_sigmaMk (M := fun c => (X'.Y c).S) (J₀ := 𝓘(ℝ, E2)) (n := ∞) (e c) (F q)).comp q hq
    refine ⟨fun t => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun z => ψ (G (θ t, z))) y, ?_, ?_⟩
    · refine ContinuousAt.comp (Z := E2 →L[ℝ] ℂ) (g := fun w => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun z => ψ (G (w, z))) y) (f := θ) ?_ hθ
      refine continuousAt_mfderiv_snd (g := fun q => ψ (G q)) (ContMDiffAt.comp (g := ψ) (f := G) (θ t₀, y) ?_ hGs.self_of_nhds)
      rw [hG0]; exact hψs
    · have hGs' : ∀ᶠ t in 𝓝 t₀, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G (θ t, y) := (hθ.prodMk continuousAt_const : ContinuousAt (fun t => (θ t, y)) t₀).eventually hGs
      filter_upwards [hG1, hs, hGs'] with t b1 b2 b3 v w hvw
      have hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => G (θ t, z)) y :=
        (ContMDiffAt.comp (g := G) (f := fun z => (θ t, z)) y b3 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      let A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => G (θ t, z)) y
      have hd' : x' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t).1) := free_mem_dom (p' t) hx'
      -- `A v = w`
      have k1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => pr (p' t) (G (θ t, z))) y ((prD (p' t) x').comp A) := by
        have k := (MultiDisks.mdifferentiableAt_proj (X'.𝓕.agrees_parO (p' t)) hd').hasMFDerivAt
        rw [← b1] at k ⊢
        exact k.comp y hg.hasMFDerivAt
      have k2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : (X.Y c).S => (Φ t).φ.φ (pr (p t) ⟨c, z⟩)) y (((Φ t).φ.D (pr (p t) ⟨c, y⟩)).comp (prD (p t) ⟨c, y⟩)) := by
        have k3 := (MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO (p t)) (free_mem_dom (p t) hx)).hasMFDerivAt
        have k4 := (((Φ t).φ.mdiff (pr (p t) ⟨c, y⟩)).hasMFDerivAt).comp (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) k3
        have k5 := k4.comp y ((contMDiff_sigmaMk (M := fun c => (X.Y c).S) (J₀ := 𝓘(ℝ, E2)) (n := ∞) c y).mdifferentiableAt (by simp)).hasMFDerivAt
        refine k5.congr_mfderiv ?_
        ext1 v
        exact congrArg (fun v => (Φ t).φ.D (pr (p t) ⟨c, y⟩) (prD (p t) ⟨c, y⟩ v)) (congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_sigmaMk (M := fun c => (X.Y c).S) (J₀ := 𝓘(ℝ, E2)) c y))
      have k3 := hasMFDerivAt_unique (k1.congr_of_eventuallyEq (b2.mono fun z hz => hz.2)) k2
      have k4 : A v = w := (MultiDisks.D_bijective (X'.𝓕.agrees_parO (p' t)) hd').1 ((congrArg (fun L : E2 →L[ℝ] E2 => L v) k3).trans hvw)
      -- the derivative of `ψ ∘ G`
      have k5 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun z => ψ (G (θ t, z))) y (((NodedSurface.sigma X'.Y).dφ ψ x').comp A) := by
        have k := (hψs.mdifferentiableAt (by simp)).hasMFDerivAt
        rw [← b1] at k ⊢
        exact k.comp y hg.hasMFDerivAt
      rw [← k4]
      exact congrArg (fun L : E2 →L[ℝ] ℂ => L v) k5.mfderiv

/-- The phases are continuous along a continuous family of parameters. -/
theorem continuousAt_turn (x : (NodedSurface.sigma X.Y).S) (h : ContinuousAt p t₀) : ContinuousAt (fun t => X.turn (p t) x) t₀ := by
  by_cases hx : x ∈ X.B.neg ∪ X.B.pos
  · have h1 : ContinuousAt (fun t => X.phaseAt ⟨x, hx⟩ (p t)) t₀ := (X.continuous_phaseAt ⟨x, hx⟩).continuousAt.comp h
    simp only [turn, dif_pos hx]
    exact ((h1.sub continuousAt_const).const_mul _).div_const _
  · simp only [turn, dif_neg hx]
    exact continuousAt_const

variable {bp : orbits H → Q}

/-- **The rays along a core-smooth family**: if at `t₀` the ray of `v` at `x` is carried by `Φ` and the transports to the ray of `v'` at `x'`, then this holds for all `t` near `t₀`. -/
theorem SmoothFamilyAt.eventually_ray [CompactSpace Q] (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (hθ : ContinuousAt θ t₀) (hpc : ContinuousAt p t₀) (hpc' : ContinuousAt p' t₀)
    (z : FreePunct X.B) (z' : FreePunct X'.B) (e₀ : (Φ t₀).φ.φ (pr (p t₀) z.1) = pr (p' t₀) z'.1) {v v' : E2} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hlim : ∀ o, X.B.orbit z.1 = some o → (bld X.hB).dom.IsDirLimit (bld X.hB).data.u z.1 v (bp o))
    (hr : ∃ r : ℝ, 0 < r ∧ (Φ t₀).φ.D (pr (p t₀) z.1) ((decoMap bp (hp t₀)).L z.1 v) = r • (decoMap bp (hp' t₀)).L z'.1 v') :
    ∀ᶠ t in 𝓝 t₀, ∃ r : ℝ, 0 < r ∧ (Φ t).φ.D (pr (p t) z.1) ((decoMap bp (hp t)).L z.1 v) = r • (decoMap bp (hp' t)).L z'.1 v' := by
  obtain ⟨h1, A, hA, h2⟩ := h.exists_dirFamily hθ (free_sub z.2) (free_sub z'.2) e₀
  obtain ⟨P, hP⟩ := X'.hB.exists_orbit (PEnd.pt_mem (.inr (.inr z')))
  have hφ := chart_hol (𝔅 := X'.𝓕.𝔅) z'.1
  have hfr : (bld X.hB).IsFree z.1 := isFree_iff.2 z.2
  have hfr' : (bld X'.hB).IsFree z'.1 := isFree_iff.2 z'.2
  -- the vector at `z'`
  have hw : ∀ t, ∃ w, (decoMap bp (hp' t)).L z'.1 w = (Φ t).φ.D (pr (p t) z.1) ((decoMap bp (hp t)).L z.1 v) := fun t => ((decoMap bp (hp' t)).bij z'.1 hfr').2 _
  choose w hw using hw
  let ζ : T → ℂ := fun t => Complex.exp (2 * Real.pi * (-(X'.turn (p' t) z'.1) : ℝ) * Complex.I) * A t ((NodedSurface.sigma X.Y).rotL z.1 (X.turn (p t) z.1) v)
  have hζ : ContinuousAt ζ t₀ := by
    have c1 := continuousAt_turn (X := X) z.1 hpc
    have c2 := continuousAt_turn (X := X') z'.1 hpc'
    have c3 : ContinuousAt (fun t => (NodedSurface.sigma X.Y).rotL z.1 (X.turn (p t) z.1) v) t₀ := by
      have : Continuous fun s : ℝ => (NodedSurface.sigma X.Y).rotL z.1 s v := by
        change Continuous fun s : ℝ => Real.cos (2 * Real.pi * s) • v + Real.sin (2 * Real.pi * s) • (NodedSurface.sigma X.Y).j.J z.1 v
        fun_prop
      exact this.continuousAt.comp c1
    have c4 : ContinuousAt (fun t => Complex.exp (2 * Real.pi * (-(X'.turn (p' t) z'.1) : ℝ) * Complex.I)) t₀ := by
      have : Continuous fun s : ℝ => Complex.exp (2 * Real.pi * ((-s : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact ContinuousAt.comp (g := fun s : ℝ => Complex.exp (2 * Real.pi * ((-s : ℝ) : ℂ) * Complex.I)) this.continuousAt c2
    exact c4.mul (hA.clm_apply c3)
  have h3 : ∀ᶠ t in 𝓝 t₀, (NodedSurface.sigma X'.Y).dφ (X'.𝓕.𝔅.chart z'.1) z'.1 (w t) = ζ t := by
    filter_upwards [h2] with t ht
    have k1 := ht _ _ (hw t).symm
    have k2 := hφ.dφ_rot (X'.turn (p' t) z'.1) (w t)
    have k3 := k1.trans k2
    refine Eq.trans ?_ (congrArg (fun a => Complex.exp (2 * Real.pi * (-(X'.turn (p' t) z'.1) : ℝ) * Complex.I) * a) k3.symm)
    rw [← mul_assoc, ← Complex.exp_add]
    refine (one_mul _).symm.trans ?_
    congr 1
    rw [← Complex.exp_zero]; congr 1; push_cast; ring
  -- the limits
  have h4 : ∀ᶠ t in 𝓝 t₀, (bld X'.hB).dom.IsDirLimit (bld X'.hB).data.u z'.1 (w t) (bp P) := by
    filter_upwards [h1] with t ht
    have hw0 : w t ≠ 0 := fun h0 => by
      have := hw t
      rw [h0, map_zero] at this
      exact (Building.DecoMap.L_ne (Building.DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (Φ t)) ((decoMap bp (hp t)).isFree hfr) ((decoMap bp (hp t)).L_ne hfr hv)) this.symm
    refine ((decoMap bp (hp' t)).lim z'.1 hfr' P hP _ hw0).1 ?_
    have k1 := ((decoMap bp (hp t)).comp (Building.DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (Φ t))).orbit z.1 hfr
    have k2 : X.B.orbit z.1 = some P := by
      refine k1.symm.trans (Eq.trans ?_ (((decoMap bp (hp' t)).orbit z'.1 hfr').trans hP))
      exact congrArg (glued (p' t) (hp' t)).data.orbit ht
    have k3 := (((decoMap bp (hp t)).comp (Building.DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (Φ t))).lim z.1 hfr P k2 v hv).2 (hlim P k2)
    rw [hw t]
    exact Eq.mp (congrArg (fun y => (glued (p' t) (hp' t)).dom.IsDirLimit (glued (p' t) (hp' t)).data.u y ((Φ t).φ.D (pr (p t) z.1) ((decoMap bp (hp t)).L z.1 v)) (bp P)) ht) k3
  -- the ray at `t₀`
  obtain ⟨r, hr, e1⟩ := hr
  have h5 : w t₀ = r • v' := ((decoMap bp (hp' t₀)).bij z'.1 hfr').1 (by rw [hw t₀, e1, map_smul])
  have hw0 : w t₀ ≠ 0 := by rw [h5]; exact smul_ne_zero hr.ne' hv'
  have h6 := ray_rigid z' hP hw0 h4.self_of_nhds
  rw [h3.self_of_nhds] at h6
  filter_upwards [hζ.eventually h6, h3, h4] with t k1 k2 k3
  obtain ⟨s, hs, e2⟩ := k1 (w t) k2 k3
  exact ⟨s * r, mul_pos hs hr, by rw [← hw t, e2, h5, map_smul, map_smul, mul_smul]⟩

/-- `Φ_*(T_p d) = T'_{p'} d'`: the isomorphism `Φ : Ψ(p) → Ψ'(p')` carries the transport of `d` to the transport of `d'`. -/
def Carries [CompactSpace Q] {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) (d : Building.DecoClass bp (bld X.hB)) (d' : Building.DecoClass bp (bld X'.hB)) : Prop :=
  Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ (transport bp hp d) = transport bp hp' d'

/-- The isomorphisms `[y] ↦ [f(y)]` of an automorphism `f` of the building at the centre carry `d` to `f_* d`. -/
theorem carries_famIso [CompactSpace Q] (f : X.Aut) {q q' : X.Sp 0} (hq : q ∈ X.O) (hq' : q' ∈ X.O) (e : q' = act f q) (d : Building.DecoClass bp (bld X.hB)) :
    Carries (famIso f hq hq' e) d (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f d) := transport_act f hq hq' e d

/-- **The transports are locally constant along core-smooth families**: if `(Φ_t)_*(T_{p(t)} d) = T'_{p'(t)} d'` for `t = t₀`, then for all `t` near `t₀`. -/
theorem SmoothFamilyAt.eventually_transport [CompactSpace Q] (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (hθ : ContinuousAt θ t₀) (hpc : ContinuousAt p t₀) (hpc' : ContinuousAt p' t₀)
    {d : Building.DecoClass bp (bld X.hB)} {d' : Building.DecoClass bp (bld X'.hB)} (e : Carries (Φ t₀) d d') : ∀ᶠ t in 𝓝 t₀, Carries (Φ t) d d' := by
  obtain ⟨d, rfl⟩ := d.exists_rep
  obtain ⟨d', rfl⟩ := d'.exists_rep
  let K : ∀ t, Building.DecoMap bp (bld X.hB) (glued (p' t) (hp' t)) := fun t => (decoMap bp (hp t)).comp (Building.DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (Φ t))
  have key : ∀ t, Carries (Φ t) d.cls d'.cls ↔ (K t).map d.cls = (decoMap bp (hp' t)).map d'.cls := fun t => by
    rw [Building.DecoMap.map_comp]; exact Iff.rfl
  simp only [key, Building.DecoMap.map_eq_map_iff] at e ⊢
  obtain ⟨e1, e2, e3, e4⟩ := e
  have fin : ((X.B.neg ∪ X.B.mark ∪ X.B.pos) ×ˢ (X'.B.neg ∪ X'.B.mark ∪ X'.B.pos)).Finite :=
    ((X.hB.finite_neg.union X.hB.finite_mark).union X.hB.finite_pos).prod ((X'.hB.finite_neg.union X'.hB.finite_mark).union X'.hB.finite_pos)
  have g1 : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ (X.B.neg ∪ X.B.mark ∪ X.B.pos) ×ˢ (X'.B.neg ∪ X'.B.mark ∪ X'.B.pos), (Φ t₀).φ.φ (pr (p t₀) q.1) = pr (p' t₀) q.2 → (Φ t).φ.φ (pr (p t) q.1) = pr (p' t) q.2 := by
    refine (eventually_all_finite fin).2 fun q hq => ?_
    by_cases hc : (Φ t₀).φ.φ (pr (p t₀) q.1) = pr (p' t₀) q.2
    · exact (h.exists_dirFamily hθ hq.1 hq.2 hc).1.mono fun t ht _ => ht
    · exact Eventually.of_forall fun t hc' => (hc hc').elim
  have g2 : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ (X.B.neg ∪ X.B.mark ∪ X.B.pos) ×ˢ (X'.B.neg ∪ X'.B.mark ∪ X'.B.pos), q.1 ∈ X.B.neg ∪ X.B.pos → q.2 ∈ X'.B.neg ∪ X'.B.pos → (Φ t₀).φ.φ (pr (p t₀) q.1) = pr (p' t₀) q.2 →
      ∃ r : ℝ, 0 < r ∧ (K t).L q.1 (d.ray q.1) = r • (decoMap bp (hp' t)).L q.2 (d'.ray q.2) := by
    refine (eventually_all_finite fin).2 fun q hq => ?_
    by_cases hc : (q.1 ∈ X.B.neg ∪ X.B.pos ∧ q.2 ∈ X'.B.neg ∪ X'.B.pos) ∧ (Φ t₀).φ.φ (pr (p t₀) q.1) = pr (p' t₀) q.2
    · exact (h.eventually_ray hθ hpc hpc' ⟨q.1, hc.1.1⟩ ⟨q.2, hc.1.2⟩ hc.2 (d.ray_ne _) (d'.ray_ne _) (d.lim _ (isFree_iff.2 hc.1.1))
        (e4 q.1 q.2 (isFree_iff.2 hc.1.1) (isFree_iff.2 hc.1.2) hc.2)).mono fun t ht _ _ _ => ht
    · exact Eventually.of_forall fun t k1 k2 k3 => (hc ⟨⟨k1, k2⟩, k3⟩).elim
  filter_upwards [g1, g2] with t k1 k2
  refine ⟨Building.list_map_eq_of_forall (fun a ha b hb hab => ?_) e1, Building.list_map_eq_of_forall (fun a ha b hb hab => ?_) e2, Building.list_map_eq_of_forall (fun a ha b hb hab => ?_) e3,
    fun x x' hx hx' hxx => ?_⟩
  · exact k1 (a, b) ⟨Or.inl (Or.inl ((d.memN a).1 ha)), Or.inl (Or.inl ((d'.memN b).1 hb))⟩ hab
  · exact k1 (a, b) ⟨Or.inr ((d.memP a).1 ha), Or.inr ((d'.memP b).1 hb)⟩ hab
  · exact k1 (a, b) ⟨Or.inl (Or.inr ((d.memM a).1 ha)), Or.inl (Or.inr ((d'.memM b).1 hb))⟩ hab
  · obtain ⟨x'', hx'', h7⟩ := (decoMap bp (hp' t₀)).exists_isFree ((K t₀).isFree hx)
    have s1 := free_sub (isFree_iff.1 hx)
    have s2 := free_sub (isFree_iff.1 hx'')
    have h8 := k1 (x, x'') ⟨s1, s2⟩ h7.symm
    obtain rfl : x' = x'' := (decoMap bp (hp' t)).injFree hx' hx'' (hxx.symm.trans h8)
    exact k2 (x, x') ⟨s1, s2⟩ (isFree_iff.1 hx) (isFree_iff.1 hx') h7.symm

end Family

/-! ## 4. Germs of transitions and the space of transitions -/

section Germs

variable {bp : orbits H → Q} {hX : X.IsFull} {hX' : X'.IsFull}

/-- **The transports are locally constant along germs of transitions**: if `Φ(x₀)_*(T_{x₀} d) = T' d'`, the transport `T'` at the target of `Φ(x₀)`, then the same holds for `Φ(x)`, `x` near `x₀`. -/
theorem IsSmoothGerm.eventually_transport [CompactSpace Q] {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (h : IsSmoothGerm hX hX' Φ S) (hS : IsOpen S)
    (hs : ∀ x ∈ S, trSrc (Φ x) = x) {x₀ : X.Space} (hx : x₀ ∈ S) {d : Building.DecoClass bp (bld X.hB)} {d' : Building.DecoClass bp (bld X'.hB)} (e : Carries (trIso (Φ x₀)) d d') :
    ∀ᶠ x in 𝓝 x₀, Carries (trIso (Φ x)) d d' := by
  obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, hiso⟩ := h x₀ hx
  have hc : ContinuousAt (fun x : X.Space => θ x.down.1) x₀ := continuousAt_of_quad hN (continuousOn_of_isScSmooth hθ) hxN
  have hv : Continuous fun x : X.Space => x.down.1 := X.isInducing_val.continuous
  have hp : ContinuousAt (fun x => (trSrc (Φ x)).down.1) x₀ := hv.continuousAt.congr (by filter_upwards [hS.mem_nhds hx] with x hx; rw [hs x hx])
  have hp' : ContinuousAt (fun x => (trTgt (Φ x)).down.1) x₀ :=
    ContinuousAt.comp (g := fun x : X'.Space => x.down.1) (f := fun x => trTgt (Φ x)) X'.isInducing_val.continuous.continuousAt (h.continuousAt_tgt hS hx)
  exact SmoothFamilyAt.eventually_transport (Φ := fun x => trIso (Φ x)) (hiso x₀ hx hxN) hc hp hp' e

end Germs

end ChartData

/-- **Properties near a point of the space of transitions** can be tested on a germ: near `a₀` the elements of `M(Ψ, Ψ')` are the values `F_{a₀}(q)`, for all equivalent transition data `F`. -/
theorem eventually_of_map {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {F F' : U.TransitionData} (e : F.Equiv F') {Ψ Ψ' : U.Unif} (a₀ : Ψ.1.Trans Ψ'.1) {P : Ψ.1.Trans Ψ'.1 → Prop}
    (h : ∀ᶠ q in 𝓝 a₀.src, P (F'.map Ψ Ψ' a₀ q)) : ∀ᶠ a : F.Tr Ψ Ψ' in 𝓝 (F.toTr a₀), P a := by
  obtain ⟨V, hV, haV, hd, heq⟩ := e Ψ Ψ' a₀
  obtain ⟨W, hW, hWo, haW⟩ := _root_.eventually_nhds_iff.1 h
  have h1 : IsOpen (X := F.Tr Ψ Ψ') (F.map Ψ Ψ' a₀ '' (V ∩ W)) := F.isOpen_image_map Ψ Ψ' a₀ (hV.inter hWo) fun q hq => (hd hq.1).1
  filter_upwards [h1.mem_nhds ⟨a₀.src, ⟨haV, haW⟩, F.map_src Ψ Ψ' a₀⟩]
  rintro _ ⟨q, hq, rfl⟩
  rw [heq hq.1]
  exact hW q hq.2

open ChartData in
/-- **The transports are locally constant on the space of transitions** `M(Ψ, Ψ')` of the polyfold structure of the buildings: if `Φ_*(T_p d) = T'_{p'} d'` at a transition `a₀ = (p, Φ, p')`, then the same holds at all
transitions near `a₀`. -/
theorem ChartData.eventually_carries [CompactSpace Q] {𝒞 : ChartData δ → Prop} (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)) {bp : orbits H → Q} {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}
    (h : ∃ a, X.uniformizer hX ∈ (buildingUniformizers δ 𝒞).F a) (h' : ∃ a, X'.uniformizer hX' ∈ (buildingUniformizers δ 𝒞).F a) (a₀ : (X.uniformizer hX).Trans (X'.uniformizer hX'))
    {d : Building.DecoClass bp (bld X.hB)} {d' : Building.DecoClass bp (bld X'.hB)} (e : Carries (trIso a₀) d d') :
    ∀ᶠ a : (basicOf _ 𝒬.T).rep.Tr ⟨X.uniformizer hX, h⟩ ⟨X'.uniformizer hX', h'⟩ in 𝓝 ((basicOf _ 𝒬.T).rep.toTr a₀), Carries (trIso (X := X) (X' := X') (hX := hX) (hX' := hX') a) d d' := by
  obtain ⟨S, -, hS, haS, h0, hs, -, hcs⟩ := 𝒬.T_germ (Ψ := ⟨X.uniformizer hX, h⟩) (Ψ' := ⟨X'.uniformizer hX', h'⟩) a₀
  refine eventually_of_map (Quotient.exact (basicOf _ 𝒬.T).mk_rep) (Ψ := ⟨X.uniformizer hX, h⟩) (Ψ' := ⟨X'.uniformizer hX', h'⟩) a₀ (P := fun a => Carries (trIso (X := X) (X' := X') (hX := hX) (hX' := hX') a) d d') ?_
  refine IsSmoothGerm.eventually_transport ((buildingCS_iff h h').1 hcs) hS hs haS ?_
  exact (congrArg (fun a : (X.uniformizer hX).Trans (X'.uniformizer hX') => Carries (trIso a) d d') h0).mpr e

end SFT
