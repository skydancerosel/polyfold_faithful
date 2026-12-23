import GWMemoir.P1Mob

/-!
# Smooth families of Möbius maps on a nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (the charts at
a smooth centre).  A map `u : S → S²` of the form `u(y) = M_{A(y)}(u₀(y))`, with `u₀` the identity
or a constant map and `A` a smooth family of Möbius maps, is described by `A`.

* `p1hdMul`, `p1hdInv`: composition and inverse of Möbius maps, on `Conf₃(S²)`;
  `p1Mob_p1hdMul`, `p1Mob_p1hdInv`, and their smoothness.
* **`P1hdTw`**: a smooth family `A : S → Conf₃(S²)` which is constant near the nodal points, with
  the same value at the two points of a nodal pair; **`P1hdTw.act`**: the map
  `y ↦ M_{A(y)}(u(y))`; `P1hdTw.act_node`: it takes equal values at the two points of a pair, if
  `u` does; `P1hdTw.act_near`: near a nodal point it is `u` followed by one Möbius map.
* `P1hdTw.of`: the constant families; `P1hdTw.mul`, `P1hdTw.inv`: pointwise composition, inverse.
* `p1hdRep c μ`: the family `y ↦ M_{c(M_μ y)} ∘ M_μ`; `p1hdRep_apply`, `contMDiff_p1hdRep`: the
  families are closed under a Möbius reparametrisation of the sphere.
* `p1hdG`: the change of the target `M_{c'(y)}⁻¹ ∘ M_{c(M_κ y)}` between two such families;
  **`p1hdG_smooth`**: it is smooth in all variables, `p1hdG_near`: where both families are constant
  it does not depend on the point.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Manifold
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Composition and inverse on `Conf₃(S²)` -/

section Alg

/-- The triple of the composite `M_p ∘ M_q`. -/
def p1hdMul (p q : p1Conf3) : p1Conf3 :=
  ⟨(p1Mob p q.1.1, p1Mob p q.1.2.1, p1Mob p q.1.2.2),
    fun h => q.2.1 (p1Mob_injective p h), fun h => q.2.2.1 (p1Mob_injective p h),
    fun h => q.2.2.2 (p1Mob_injective p h)⟩

lemma p1hd_pt_ne {i j : Fin 3} (h : i ≠ j) : (pt i : S2) ≠ pt j := fun h' => h (pt_injective h')

lemma p1hd_mobInv_injective (p : p1Conf3) : Injective (p1MobInv p) := fun x y h => by
  rw [← p1Mob_p1MobInv p x, h, p1Mob_p1MobInv]

/-- The triple of the inverse `M_p⁻¹`. -/
def p1hdInv (p : p1Conf3) : p1Conf3 :=
  ⟨(p1MobInv p (pt 0), p1MobInv p (pt 1), p1MobInv p (pt 2)),
    fun h => p1hd_pt_ne (by decide) (p1hd_mobInv_injective p h),
    fun h => p1hd_pt_ne (by decide) (p1hd_mobInv_injective p h),
    fun h => p1hd_pt_ne (by decide) (p1hd_mobInv_injective p h)⟩

theorem p1Mob_p1hdMul (p q : p1Conf3) (y : S2) : p1Mob (p1hdMul p q) y = p1Mob p (p1Mob q y) := by
  have h := p1Mob_unique (p1hdMul p q) (p1MAutComp (p1MobAut q) (p1MobAut p)) fun i => by
    change p1Mob p (p1Mob q (pt i)) = _
    rw [p1Mob_eval]; fin_cases i <;> rfl
  exact (congrFun h y).symm

theorem p1Mob_p1hdInv (p : p1Conf3) (y : S2) : p1Mob (p1hdInv p) y = p1MobInv p y := by
  have h := p1Mob_unique (p1hdInv p) (p1MobAut p).symm fun i => by fin_cases i <;> rfl
  exact (congrFun h y).symm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A smooth family of Möbius maps applied to a smooth map. -/
theorem p1hd_mob_smoothAt {c : M → p1Conf3} {u : M → S2} {x : M}
    (hc : ContMDiffAt IM p1I3 ∞ c x) (hu : ContMDiffAt IM 𝓘(ℝ, E2) ∞ u x) :
    ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => p1Mob (c y) (u y)) x := by
  have h : ContMDiffAt IM (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun y => ((c y, u y) : p1Conf3 × S2)) x :=
    hc.prodMk hu
  have h1 : ContMDiffAt IM 𝓘(ℝ, E2) ∞ ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      fun y => ((c y, u y) : p1Conf3 × S2)) x :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) x (contMDiff_p1Mob _) h
  exact h1

/-- The inverse of a smooth family of Möbius maps applied to a smooth map. -/
theorem p1hd_mobInv_smoothAt {c : M → p1Conf3} {u : M → S2} {x : M}
    (hc : ContMDiffAt IM p1I3 ∞ c x) (hu : ContMDiffAt IM 𝓘(ℝ, E2) ∞ u x) :
    ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => p1MobInv (c y) (u y)) x := by
  have h : ContMDiffAt IM (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun y => ((c y, u y) : p1Conf3 × S2)) x :=
    hc.prodMk hu
  have h1 : ContMDiffAt IM 𝓘(ℝ, E2) ∞ ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
      fun y => ((c y, u y) : p1Conf3 × S2)) x :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) x (contMDiff_p1MobInv _) h
  exact h1

/-- Smoothness into `Conf₃(S²)` is smoothness of the three points. -/
theorem p1hd_conf_smoothAt {c : M → p1Conf3} {x : M}
    (h0 : ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => (c y).1.1) x)
    (h1 : ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => (c y).1.2.1) x)
    (h2 : ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => (c y).1.2.2) x) : ContMDiffAt IM p1I3 ∞ c x := by
  have h : ContMDiffAt IM p1I3 ∞ (fun y => ((c y).1 : S2 × S2 × S2)) x := h0.prodMk (h1.prodMk h2)
  exact (ContMDiffAt.subtypeVal_comp_iff p1Conf3 c x).1 h

/-- The three points of a smooth family are smooth. -/
theorem p1hd_conf_val {c : M → p1Conf3} {x : M} (h : ContMDiffAt IM p1I3 ∞ c x) :
    ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => (c y).1.1) x ∧
      ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => (c y).1.2.1) x ∧
      ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun y => (c y).1.2.2) x := by
  have h1 : ContMDiffAt IM p1I3 ∞ (fun y => ((c y).1 : S2 × S2 × S2)) x :=
    (ContMDiffAt.subtypeVal_comp_iff p1Conf3 c x).2 h
  exact ⟨h1.fst, h1.snd.fst, h1.snd.snd⟩

theorem p1hdMul_smoothAt {c d : M → p1Conf3} {x : M} (hc : ContMDiffAt IM p1I3 ∞ c x)
    (hd : ContMDiffAt IM p1I3 ∞ d x) : ContMDiffAt IM p1I3 ∞ (fun y => p1hdMul (c y) (d y)) x := by
  obtain ⟨h0, h1, h2⟩ := p1hd_conf_val hd
  exact p1hd_conf_smoothAt (p1hd_mob_smoothAt hc h0) (p1hd_mob_smoothAt hc h1)
    (p1hd_mob_smoothAt hc h2)

theorem p1hdInv_smoothAt {c : M → p1Conf3} {x : M} (hc : ContMDiffAt IM p1I3 ∞ c x) :
    ContMDiffAt IM p1I3 ∞ (fun y => p1hdInv (c y)) x :=
  p1hd_conf_smoothAt (p1hd_mobInv_smoothAt hc contMDiffAt_const)
    (p1hd_mobInv_smoothAt hc contMDiffAt_const) (p1hd_mobInv_smoothAt hc contMDiffAt_const)

end Alg

/-! ## 2. Twists of a nodal surface -/

/-- **A twist of a nodal surface**: a smooth family of Möbius maps, constant near the nodal points,
with the same value at the two points of a nodal pair. -/
structure P1hdTw {m : ℕ} (X : NodalSurface m) where
  /-- The family. -/
  c : X.S → p1Conf3
  smooth : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c
  const : ∀ p ∈ X.nodes, ∃ c₀, ∀ z ∈ p, ∀ᶠ y in 𝓝 z, c y = c₀

namespace P1hdTw

variable {m : ℕ} {X : NodalSurface m}

/-- **The twisted map** `y ↦ M_{A(y)}(u(y))`. -/
def act (A : P1hdTw X) (u : X.S → S2) (y : X.S) : S2 := p1Mob (A.c y) (u y)

lemma act_apply (A : P1hdTw X) (u : X.S → S2) (y : X.S) : A.act u y = p1Mob (A.c y) (u y) := rfl

/-- The twisted map takes equal values at the two points of a nodal pair, if `u` does. -/
theorem act_node (A : P1hdTw X) {u : X.S → S2} {x y : X.S} (h : s(x, y) ∈ X.nodes)
    (hu : u x = u y) : A.act u x = A.act u y := by
  obtain ⟨c₀, h0⟩ := A.const _ h
  rw [act, act, (h0 x (Sym2.mem_mk_left x y)).self_of_nhds,
    (h0 y (Sym2.mem_mk_right x y)).self_of_nhds, hu]

/-- Near a nodal point the twist is the value at that point. -/
theorem near (A : P1hdTw X) {p : Sym2 X.S} (hp : p ∈ X.nodes) {z : X.S} (hz : z ∈ p) :
    ∀ᶠ y in 𝓝 z, A.c y = A.c z := by
  obtain ⟨c₀, h0⟩ := A.const p hp
  have h := h0 z hz
  filter_upwards [h] with y hy
  rw [hy, h.self_of_nhds]

/-- Near a nodal point the twisted map is `u` followed by one Möbius map. -/
theorem act_near (A : P1hdTw X) (u : X.S → S2) {p : Sym2 X.S} (hp : p ∈ X.nodes) {z : X.S}
    (hz : z ∈ p) : ∀ᶠ y in 𝓝 z, A.act u y = p1Mob (A.c z) (u y) :=
  (A.near hp hz).mono fun y hy => by rw [act, hy]

theorem act_smoothAt (A : P1hdTw X) {u : X.S → S2} {x : X.S}
    (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (A.act u) x := p1hd_mob_smoothAt (A.smooth x) hu

theorem act_smooth (A : P1hdTw X) {u : X.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (A.act u) := fun x => A.act_smoothAt (hu x)

theorem act_continuous (A : P1hdTw X) {u : X.S → S2} (hu : Continuous u) :
    Continuous (A.act u) := by
  have h : Continuous (fun y => ((A.c y, u y) : p1Conf3 × S2)) :=
    A.smooth.continuous.prodMk hu
  have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      fun y => ((A.c y, u y) : p1Conf3 × S2)) := contMDiff_p1Mob.continuous.comp h
  exact h1

variable (X) in
/-- The constant twist. -/
def of (c₀ : p1Conf3) : P1hdTw X := ⟨fun _ => c₀, contMDiff_const, fun _ _ => ⟨c₀, fun _ _ =>
  Eventually.of_forall fun _ => rfl⟩⟩

@[simp] lemma of_act (c₀ : p1Conf3) (u : X.S → S2) (y : X.S) :
    (of X c₀).act u y = p1Mob c₀ (u y) := rfl

/-- Pointwise composition of twists. -/
def mul (A B : P1hdTw X) : P1hdTw X where
  c y := p1hdMul (A.c y) (B.c y)
  smooth y := p1hdMul_smoothAt (A.smooth y) (B.smooth y)
  const p hp := by
    obtain ⟨a, ha⟩ := A.const p hp
    obtain ⟨b, hb⟩ := B.const p hp
    exact ⟨p1hdMul a b, fun z hz => by
      filter_upwards [ha z hz, hb z hz] with y h1 h2
      rw [h1, h2]⟩

/-- The pointwise inverse of a twist. -/
def inv (A : P1hdTw X) : P1hdTw X where
  c y := p1hdInv (A.c y)
  smooth y := p1hdInv_smoothAt (A.smooth y)
  const p hp := by
    obtain ⟨a, ha⟩ := A.const p hp
    exact ⟨p1hdInv a, fun z hz => by
      filter_upwards [ha z hz] with y h1
      rw [h1]⟩

theorem mul_act (A B : P1hdTw X) (u : X.S → S2) : (A.mul B).act u = A.act (B.act u) :=
  funext fun _ => p1Mob_p1hdMul _ _ _

theorem inv_act (A : P1hdTw X) (u : X.S → S2) (y : X.S) :
    A.inv.act u y = p1MobInv (A.c y) (u y) := p1Mob_p1hdInv _ _

theorem inv_act_act (A : P1hdTw X) (u : X.S → S2) : A.inv.act (A.act u) = u :=
  funext fun y => by rw [inv_act, act, p1MobInv_p1Mob]

theorem act_inv_act (A : P1hdTw X) (u : X.S → S2) : A.act (A.inv.act u) = u :=
  funext fun y => by rw [act, inv_act, p1Mob_p1MobInv]

end P1hdTw

/-! ## 3. Reparametrisation of the sphere -/

/-- **The reparametrised family** `y ↦ M_{c(M_μ y)} ∘ M_μ`. -/
def p1hdRep (c : S2 → p1Conf3) (μ : p1Conf3) (y : S2) : p1Conf3 := p1hdMul (c (p1Mob μ y)) μ

theorem p1hdRep_apply (c : S2 → p1Conf3) (μ : p1Conf3) (y w : S2) :
    p1Mob (p1hdRep c μ y) w = p1Mob (c (p1Mob μ y)) (p1Mob μ w) := p1Mob_p1hdMul _ _ _

theorem contMDiff_p1hdRep {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) (μ : p1Conf3) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (p1hdRep c μ) := fun y =>
  p1hdMul_smoothAt (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) y (hc _)
    (p1hd_mob_smoothAt contMDiffAt_const contMDiffAt_id)) contMDiffAt_const

/-- If `c` is constant near `M_μ z`, the reparametrised family is constant near `z`. -/
theorem p1hdRep_near {c : S2 → p1Conf3} {μ c₀ : p1Conf3} {z : S2}
    (h : ∀ᶠ y in 𝓝 (p1Mob μ z), c y = c₀) : ∀ᶠ y in 𝓝 z, p1hdRep c μ y = p1hdMul c₀ μ := by
  have hμ : Continuous (p1Mob μ) := (p1MobAut μ).smooth_φ.continuous
  filter_upwards [hμ.continuousAt.eventually h] with y hy
  rw [p1hdRep, hy]

/-! ## 4. The change of the target between two families -/

section Change

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]

/-- **The change of the target** `M_{c'(y)}⁻¹ ∘ M_{c(M_κ y)}` between two families. -/
def p1hdG (c c' : S2 → p1Conf3) (cf : Pa → p1Conf3) (κ : Pa) (y w : S2) : S2 :=
  p1MobInv (c' y) (p1Mob (c (p1Mob (cf κ) y)) w)

/-- **It is smooth in all variables.** -/
theorem p1hdG_smooth {c c' : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)
    (hc' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c') {Λ : Set Pa} {cf : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) :
    ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => p1hdG c c' cf q.1 q.2.1 q.2.2) (κ, y, w) := by
  intro κ hκ y w
  have hy : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => q.2.1) (κ, y, w) := contMDiffAt_fst.comp (κ, y, w) contMDiffAt_snd
  have hw : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => q.2.2) (κ, y, w) := contMDiffAt_snd.comp (κ, y, w) contMDiffAt_snd
  have hκ' : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pa × S2 × S2 => cf q.1) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Pa)) (κ, y, w) (hcf κ hκ) contMDiffAt_fst
  have h3 : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pa × S2 × S2 => c (p1Mob (cf q.1) q.2.1)) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (κ, y, w) (hc _) (p1hd_mob_smoothAt hκ' hy)
  have h5 : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pa × S2 × S2 => c' q.2.1) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (κ, y, w) (hc' _) hy
  exact p1hd_mobInv_smoothAt h5 (p1hd_mob_smoothAt h3 hw)

omit [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] in
/-- Where both families are constant, the change of the target does not depend on the point. -/
theorem p1hdG_near {c c' : S2 → p1Conf3} {cf : Pa → p1Conf3} {κ : Pa} {y : S2} {c₀ c₀' : p1Conf3}
    (h : c (p1Mob (cf κ) y) = c₀) (h' : c' y = c₀') (w : S2) :
    p1hdG c c' cf κ y w = p1Mob (p1hdMul (p1hdInv c₀') c₀) w := by
  rw [p1hdG, h, h', p1Mob_p1hdMul, p1Mob_p1hdInv]

end Change

end GWMemoir
