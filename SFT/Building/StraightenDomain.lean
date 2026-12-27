import SFT.Building.StraightenDomainCore

/-!
# Decomposition of the members of a uniformizing family, for varying coordinates at the nodal points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.19.

Let `o = (a, v) ↦ α_{(a, v)}` be a uniformizing family for the noded surface `(S, j)` with marked points, glued with the coordinates `z_x` at the nodal points `x` and with the exponential gluing
profile, `c(a_x)` the gluing constant.  Let `h_x = G_x((τ, v), z_x)` be holomorphic coordinates at the nodal points which depend smoothly on `v` and on finitely many further parameters `τ`.  Then for
`y = (τ, (a, v))` near `(τ₀, 0)` the surface `α_{(a, v)}` is glued from `(S, j(v'))` with the coordinates `h_x` for the parameter `(τ, v')`, where `(b, v')` is a function of `y`.

**`VaryGluing`** contains the maps `ϑ_y : S → α_{(a, v)}` which describe this, and their properties:

* `(b, v')` is a smooth function of `(τ, (a, v))`, with a smooth inverse for fixed `τ`; `b_x = 0` if and only if `a_x = 0`, and `v' = v` for `a = 0`;
* `ϑ_y` is onto, holomorphic for `j(v')`, and `ϑ_y(p) = ϑ_y(q)` if and only if `p = q` or `h_x(p) h_{x'}(q) = c(b_x) ≠ 0` for a nodal point `x` with partner `x'`; it preserves the marked points and
  the nodal points with `a_x = 0`;
* *in the necks* `ϑ_y` is `z ↦ z exp U_x(y, z, c(a_x)/z)`; `U_x` is smooth up to `a = 0`, vanishes at `((τ₀, 0), 0, 0)`, and is holomorphic in `z` for `c = 0`.  These are the hypotheses of
  `exists_straightening_vary`;
* *on the core* `ϑ_y(p) = [θ_y(p)]` with embeddings `θ_y` which are smooth in `(y, p)` up to `a = 0`, and the identity for `a = 0`.

* **`exists_varyGluing`**: such maps exist for all families of coordinates (`NodalDiscs`), near every `(τ₀, 0)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type} {α : MarkedSurface L} (F : LocalFamily α) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} (B : NodalDiscs α.X (P × F.𝔡.E) O)

/-- **The surfaces `α_{(a, v)}` glued from `(S, j(v'))` with the coordinates `h_x = G_x((τ, v'), z_x)`**, for `y = (τ, (a, v))` near `(τ₀, 0)`. -/
structure VaryGluing (τ₀ : P) where
  /-- the annuli are contained in the disks `|h_x| < r` -/
  r : ℝ
  r_pos : 0 < r
  r_lt : r < 1
  /-- the parameter `(a, v)` as an element of the domain of the family -/
  o : P × F.Param → F.O
  o_val : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), (o y).1 = y.2
  /-- the gluing parameters for the coordinates `h_x` -/
  b : P × F.Param → α.X.nodes → ℂ
  /-- the parameter `v'` of the almost complex structure -/
  v : P × F.Param → F.𝔡.E
  smooth : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ (fun y => (b y, v y)) y
  mem : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), (y.1, v y) ∈ O ∧ v y ∈ F.𝔡.V
  b_eq_zero_iff : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, b y e = 0 ↔ y.2.1 e = 0
  const_lt : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, ‖gluingConst (b y e)‖ < r ^ 2
  /-- for `a = 0` nothing changes -/
  ident : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → b y = 0 ∧ v y = y.2.2
  /-- the inverse function: `(a, v)` as a function of `(τ, (b, v'))` -/
  A : P × F.Param → F.Param
  smooth_A : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ A y
  A_right : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), A (y.1, (b y, v y)) = y.2
  A_left : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), (b (y.1, A y), v (y.1, A y)) = y.2
  /-- the maps `ϑ_y` -/
  map : ∀ y : P × F.Param, α.X.S → F.𝒟.Glued (F.c .exponential (o y))
  surj : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ ζ, ∃ p ∈ B.dom F.𝒟 r (b y) (y.1, v y), map y p = ζ
  /-- the identification in the annuli `h_x h_{x'} = c(b_x)` -/
  eq_iff : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p ∈ B.dom F.𝒟 r (b y) (y.1, v y), ∀ q ∈ B.dom F.𝒟 r (b y) (y.1, v y),
    (map y p = map y q ↔ p = q ∨ ∃ x, B.Rel F.𝒟 r (b y) (y.1, v y) x p q)
  hol : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p ∈ B.dom F.𝒟 r (b y) (y.1, v y), Intertwines (F.𝔡.j (v y)) (F.surf .exponential (o y)).X.j (map y) p
  mark : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ m ∈ α.marks, m ∈ B.dom F.𝒟 r (b y) (y.1, v y) ∧ map y m = F.𝒟.proj (F.c .exponential (o y)) m
  node : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ x : nodalPts α.X, y.2.1 (nodeOf x) = 0 → x.1 ∈ B.dom F.𝒟 r (b y) (y.1, v y) ∧ map y x.1 = F.𝒟.proj (F.c .exponential (o y)) x.1
  map_ident : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → ∀ p, map y p = F.𝒟.proj (F.c .exponential (o y)) p
  /-- the remainder in the necks -/
  U : nodalPts α.X → (P × F.Param) × (ℂ × ℂ) → ℂ
  /-- the radius of the necks -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  smooth_U : ∀ x, ∀ᶠ q in 𝓝 ((τ₀, (0 : F.Param)), ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ (U x) q
  holo_U : ∀ x, ∀ᶠ q : (P × F.Param) × ℂ in 𝓝 ((τ₀, (0 : F.Param)), (0 : ℂ)), DifferentiableAt ℂ (fun z => U x (q.1, (z, 0))) q.2
  U_zero : ∀ x, U x ((τ₀, 0), (0, 0)) = 0
  U_ident : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → ∀ x, ∀ z : ℂ, ‖z‖ < ρ → U x (y, (z, 0)) = 0
  /-- the normal form in the necks -/
  neck : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ x, ∀ z : ℂ, ‖z‖ < ρ → (y.2.1 (nodeOf x) ≠ 0 → ‖gluingConst (y.2.1 (nodeOf x))‖ / ρ < ‖z‖) →
    F.𝒟.pt x z ∈ B.dom F.𝒟 r (b y) (y.1, v y) ∧ ‖z * Complex.exp (U x (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))‖ < 1 ∧
    F.𝒟.pt x (z * Complex.exp (U x (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))) ∈ F.𝒟.dom (F.c .exponential (o y)) ∧
    map y (F.𝒟.pt x z) = F.𝒟.proj (F.c .exponential (o y)) (F.𝒟.pt x (z * Complex.exp (U x (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))))
  /-- the embeddings of the core -/
  core : ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ 1 → ∃ θ : (P × F.Param) × α.X.S → α.X.S,
    (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p, (∀ x, p ∉ F.𝒟.disk x r₀) → ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (y, p) ∧
      p ∈ B.dom F.𝒟 r (b y) (y.1, v y) ∧ θ (y, p) ∈ F.𝒟.dom (F.c .exponential (o y)) ∧ F.𝒟.proj (F.c .exponential (o y)) (θ (y, p)) = map y p ∧ (∀ x, θ (y, p) ∉ F.𝒟.disk x (r₀ / 2)) ∧
      Intertwines (F.𝔡.j (v y)) (F.𝔡.j y.2.2) (fun p => θ (y, p)) p) ∧
    (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), InjOn (fun p => θ (y, p)) {p | ∀ x, p ∉ F.𝒟.disk x r₀}) ∧
    ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → ∀ p, (∀ x, p ∉ F.𝒟.disk x r₀) → θ (y, p) = p

namespace PreGluing

variable {F B} {hO : IsOpen O} {τ₀ : P} (S : PreGluing F hO B τ₀)

/-- `(τ, (b, v')) ↦ (τ, (b l², v'))`, with the product for the gluing constants. -/
def scale (y : P × F.Param) : P × F.Param := (y.1, (fun e => mulPar (y.2.1 e, (S.l.1 : ℂ) ^ 2), y.2.2))

lemma scale_zero : S.scale (τ₀, 0) = (τ₀, 0) := Prod.ext rfl (Prod.ext (funext fun _ => mulPar_zero_left _) rfl)

lemma contDiffAt_mulPar_comp {u : ℂ} (hu : u ≠ 0) {f : P × F.Param → α.X.nodes → ℂ} {y : P × F.Param} (hf : ContDiffAt ℝ ∞ f y) (h : ∀ e, ‖gluingConst (f y e) * u‖ < 1) :
    ContDiffAt ℝ ∞ (fun y e => mulPar (f y e, u)) y :=
  contDiffAt_pi.2 fun e => ContDiffAt.comp y (g := mulPar) (f := fun y => (f y e, u)) (contDiffAt_mulPar hu (h e)) ((contDiffAt_pi.1 hf e).prodMk contDiffAt_const)

lemma eventually_scale_lt : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, ‖gluingConst (y.2.1 e) * (S.l.1 : ℂ) ^ 2‖ < 1 ∧ ‖gluingConst (y.2.1 e)‖ < 1 := by
  have hl : 0 < S.l.1 ^ 2 := pow_pos S.l.pos 2
  filter_upwards [eventually_const_lt (F := F) (τ₀ := τ₀) (inv_pos.2 hl), eventually_const_lt (F := F) (τ₀ := τ₀) one_pos] with y a1 a2 e
  refine ⟨?_, a2 e⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.l.pos]
  have := mul_lt_mul_of_pos_right (a1 e) hl
  rwa [inv_mul_cancel₀ hl.ne'] at this

lemma eventually_smooth_scale : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ S.scale y := by
  filter_upwards [S.eventually_scale_lt] with y a1
  exact contDiffAt_fst.prodMk ((contDiffAt_mulPar_comp (pow_ne_zero 2 S.l.ne_zero) (contDiffAt_fst.comp y contDiffAt_snd) fun e => (a1 e).1).prodMk (contDiffAt_snd.comp y contDiffAt_snd))

lemma tendsto_scale : Tendsto S.scale (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
  have := S.eventually_smooth_scale.self_of_nhds.continuousAt.tendsto; rwa [S.scale_zero] at this

include S in
/-- The data `VaryGluing` from the germ. -/
theorem exists_varyGluing (hα : α.Admissible) : Nonempty (VaryGluing F B τ₀) := by
  have hg := S.eventually_good
  have hl2 : (S.l.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 S.l.ne_zero
  choose U ρ hρ hρ1 u1 u2 u3 u4 u5 using S.exists_neck
  -- one radius for all nodal points
  obtain ⟨ρ', hρ', hρ1', hle⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < 1 ∧ ∀ x, ρ' ≤ ρ x := by
    rcases isEmpty_or_nonempty (nodalPts α.X) with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, fun x => h.elim x⟩
    · obtain ⟨x₀, hx₀⟩ := Finite.exists_min ρ
      exact ⟨ρ x₀, hρ x₀, hρ1 x₀, hx₀⟩
  have hneck : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ x, ∀ z : ℂ, ‖z‖ < ρ' → (y.2.1 (nodeOf x) ≠ 0 → ‖gluingConst (y.2.1 (nodeOf x))‖ / ρ' < ‖z‖) →
      F.𝒟.pt x z ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧ ‖z * Complex.exp (U x (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))‖ < 1 ∧
      F.𝒟.pt x (z * Complex.exp (U x (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))) ∈ F.𝒟.dom (F.c .exponential (S.o y)) ∧
      S.map y (F.𝒟.pt x z) = F.𝒟.proj (F.c .exponential (S.o y)) (F.𝒟.pt x (z * Complex.exp (U x (y, (z, gluingConst (y.2.1 (nodeOf x)) / z))))) := by
    filter_upwards [eventually_all.2 u5] with y a1 x z hz hz'
    exact a1 x z (hz.trans_le (hle x)) fun h => (div_le_div_of_nonneg_left (norm_nonneg _) hρ' (hle x)).trans_lt (hz' h)
  let A : P × F.Param → F.Param := fun y => (S.μ (discPar F hO B S.l (S.scale y))).1
  have hsA : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ A y := by
    have a1 : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), SmoothInto (discPar F hO B S.l) y := S.good.eventually_nhds.mono fun y h => smoothInto_discPar h
    have a2 := a1.self_of_nhds.continuousAt.eventually S.germ
    filter_upwards [S.tendsto_scale.eventually a1, S.tendsto_scale.eventually a2, S.eventually_smooth_scale] with y b1 b2 b3
    exact ContDiffAt.comp y (g := fun y => (S.μ (discPar F hO B S.l y)).1) (b2.smooth _ _ _ rfl b1).1 b3
  exact ⟨{
    r := S.r
    r_pos := S.r_pos
    r_lt := S.r_lt
    o := S.o
    o_val := hg.mono fun y h => h.o_val
    b := S.b
    v := fun y => (S.N y).2
    smooth := by
      filter_upwards [hg, S.smooth] with y a1 a2
      exact (contDiffAt_mulPar_comp (inv_ne_zero hl2) (contDiffAt_fst.comp y a2) a1.norm_lt).prodMk (contDiffAt_snd.comp y a2)
    mem := hg.mono fun y h => ⟨h.good.memW, (F.subset h.good.mem).2⟩
    b_eq_zero_iff := hg.mono fun y h => h.b_eq_zero_iff
    const_lt := hg.mono fun y h => h.const_b_lt
    ident := hg.mono fun y h h0 => ⟨funext fun e => (h.b_eq_zero_iff e).2 (congrFun h0 e), congrArg Prod.snd (h.map_ident h0).1⟩
    A := A
    smooth_A := hsA
    A_right := by
      filter_upwards [hg, S.right] with y a1 a2
      have b1 : S.scale (y.1, (S.b y, (S.N y).2)) = (y.1, S.N y) := Prod.ext rfl (Prod.ext (funext fun e => by
        change mulPar (mulPar ((S.N y).1 e, ((S.l.1 : ℂ) ^ 2)⁻¹), (S.l.1 : ℂ) ^ 2) = (S.N y).1 e
        have := mulPar_mulPar (inv_ne_zero hl2) (a1.norm_lt e) (by
          obtain ⟨x, rfl⟩ := exists_nodeOf e
          rw [← a1.par_at]; exact (GluingProfile.exponential.par (S.t y).1).norm_lt x)
        rwa [inv_inv] at this) rfl)
      change (S.μ (discPar F hO B S.l (S.scale (y.1, (S.b y, (S.N y).2))))).1 = y.2
      rw [b1]; exact a2
    A_left := by
      filter_upwards [S.tendsto_scale.eventually S.left, S.eventually_scale_lt] with y a1 a2
      have b1 : S.N (y.1, A y) = (S.scale y).2 := a1
      have b2 : ∀ e, S.b (y.1, A y) e = y.2.1 e := fun e => by
        change mulPar ((S.N (y.1, A y)).1 e, ((S.l.1 : ℂ) ^ 2)⁻¹) = y.2.1 e
        rw [b1]; exact mulPar_mulPar hl2 (a2 e).1 (a2 e).2
      have b3 := congrArg Prod.snd b1
      exact Prod.ext (funext b2) b3
    map := S.map
    surj := hg.mono fun y h => h.map_surj
    eq_iff := hg.mono fun y h p hp q hq => h.map_eq_iff hp hq
    hol := hg.mono fun y h p hp => h.intertwines_map hp
    mark := S.map_mark hα
    node := by
      filter_upwards [hneck] with y a1 x hx
      obtain ⟨b1, -, -, b4⟩ := a1 x 0 (by rw [norm_zero]; exact hρ') fun h => absurd hx h
      rw [zero_mul] at b4
      rw [pt_zero] at b1 b4
      exact ⟨b1, b4⟩
    map_ident := hg.mono fun y h h0 => (h.map_ident h0).2
    U := U
    ρ := ρ'
    ρ_pos := hρ'
    ρ_lt := hρ1'
    smooth_U := u1
    holo_U := u2
    U_zero := u3
    U_ident := (eventually_all.2 u4).mono fun y h h0 x z hz => h x h0 z (hz.trans_le (hle x))
    neck := hneck
    core := fun r₀ h h' => S.exists_core h h' }⟩

end PreGluing

variable {F}

/-- **The decomposition exists**: for every uniformizing family (exponential gluing profile), every smooth family `h_x = G_x((τ, v), z_x)` of holomorphic coordinates at the nodal points, with
finitely many parameters `τ`, and every `τ₀`, the surfaces `α_{(a, v)}` are glued from `(S, j(v'))` with the coordinates `h_x`, for `(τ, (a, v))` near `(τ₀, 0)`, and this is smooth up to `a = 0`. -/
theorem exists_varyGluing (hF : IsUniformizing .exponential F) (hO : IsOpen O) {τ₀ : P} (h₀ : (τ₀, (0 : F.𝔡.E)) ∈ O) : Nonempty (VaryGluing F B τ₀) :=
  (exists_preGluing hO B hF h₀).some.exists_varyGluing hF.adm

/-- For the coordinates `z_x` themselves. -/
example (hF : IsUniformizing .exponential F) (τ₀ : P) : Nonempty (VaryGluing F (NodalDiscs.idDiscs α.X (univ : Set (P × F.𝔡.E))) τ₀) :=
  exists_varyGluing _ hF isOpen_univ (mem_univ _)

/-- **The remainders `U_x` satisfy the hypotheses of `exists_discFamily`** (and of `exists_straightening_vary`): there are smooth families of maps of the disc, with parameter `(y, c)`, which are
`z exp U_x(y, z, c/z)` for `r ≤ |z| ≤ ε` and `z exp U_x(y, z, 0)` near `0`. -/
theorem VaryGluing.exists_discFamily {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} (S : VaryGluing F B τ₀) (x : nodalPts α.X) :
    ∃ (ε : ℝ) (g₀ : ℂ → ℂ), 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε → ∃ (Q : Set ((P × F.Param) × ℂ)) (Γ Γ' : DiscFamily ((P × F.Param) × ℂ) Q), IsOpen Q ∧ ((τ₀, 0), 0) ∈ Q ∧
      (∀ z, Γ.G (((τ₀, 0), 0), z) = g₀ z) ∧ (∀ q ∈ Q, ∀ z, Γ.G (q, Γ'.G (q, z)) = z ∧ Γ'.G (q, Γ.G (q, z)) = z) ∧
      (∀ q ∈ Q, ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ ε → Γ.G (q, z) = z * Complex.exp (S.U x (q.1, (z, q.2 / z)))) ∧
      ∀ q ∈ Q, ∀ z, ‖z‖ ≤ r / 2 → Γ.G (q, z) = z * Complex.exp (S.U x (q.1, (z, 0))) :=
  SFT.exists_discFamily (S.smooth_U x) (S.holo_U x) (S.U_zero x)

end SFT
