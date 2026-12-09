import GWMemoir.Torus4Glob
import GWMemoir.NodeProp24Kod

/-!
# The nodal chart `12 | 34` and the smooth chart of `Z_{0,4}(T^{2n})`: the transition set

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 30),
§3.3 (Theorem 3.13, Lemmas 3.14–3.17, pp. 70–73), for the family of `GWMemoir.Torus4Glob`.

For `0 < |a| < 1/2` the glued sphere `S_a` of the nodal chart is, as a noded Riemann surface,
the normal form `S(λ(a))` of the smooth chart, `λ(a) = κ(c(a))` with `κ(c) = -2ic/(1 - c²)`
holomorphic and `c` the gluing coordinate of `GWMemoir.NodeDef212Coord` (`t4gDom_eq`, by
definition).  So the isomorphisms between objects of the two charts are the identity of `S²`,
and `M(Ψ_{12|34, q}, Ψ_sm)` is the set of `(p, (κ, [ξ]))` with `a ≠ 0`, `κ = λ(a)` and
`π ∘ ξ = u_p` (`t4g_transSet_node_sm`), the graph of `p ↦ (λ(a), [ξ_p])` over `{a ≠ 0}` once
`ξ_p` lifts `u_p`.

The analytic content of Theorem 3.13 for this pair (Lemma 3.17 with Theorem 2.55 and its
corollary on the region `a ≠ 0`) is the statement `T4gNodeSmSc`: there is a lift `ξ_p ∈ E₀` of
`u_p = π ∘ (φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹)` such that `p ↦ (λ(a), [ξ_p])` is an sc-diffeomorphism of
`{a ≠ 0} ⊂ O_q` onto an open subset of `ℂ \ {0, 1} × E₀ / Λ'`.  Under it both local transition
properties of the pair hold (`t4g_localTrans_node_sm`, `t4g_localTrans_sm_node`).

## What is formalized

* `t4gLam`, `t4gLam_mem`, `t4gLam_injOn`, `t4gLam_fderiv_bijective`,
  `t4gLam_kappa_holomorphic`; **`t4gDom_eq`**: `S_a = S(λ(a))`.
* **`t4g_node_eq_smooth`**, **`t4g_node_iso_smooth`**: `Ψ_{12|34}(p) ≅ Ψ_sm(κ, ξ)` iff `a ≠ 0`,
  `κ = λ(a)` and `π ∘ ξ = u_p`, and then the two stable maps are equal.
* **`t4g_transSet_node_sm`**: the transition set in the coordinates of the two charts.
* `t4gTau`, `T4gNodeSmSc`; **`t4g_localTrans_node_sm`**, **`t4g_localTrans_sm_node`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The fourth marked point `λ(a)` of `S_a` -/

section Lam

/-- **The cross-ratio coordinate of `S_a`**: `λ(a) = κ(c(a))`, the fourth marked point of the
normal form isomorphic to `S_a`. -/
def t4gLam (a : ℂ) : ℂ := nodeSa_kappa (nodeSa_c a)

variable {a : ℂ}

lemma t4gLam_ne_zero (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : t4gLam a ≠ 0 :=
  nodeSa_kappa_ne_zero (nodeSa_c_ne_zero a) (by linarith [nodeSa_norm_c_lt ha0 ha])

lemma t4gLam_ne_one (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : t4gLam a ≠ 1 :=
  nodeSa_kappa_ne_one (nodeSa_norm_c_lt ha0 ha)

lemma t4gLam_mem (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : t4gLam a ∈ torus4ΛStd :=
  ⟨t4gLam_ne_zero ha0 ha, t4gLam_ne_one ha0 ha⟩

/-- `λ` is injective on `0 < |a| < 1/2`. -/
theorem t4gLam_injOn {a' : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0)
    (ha' : ‖a'‖ < 1 / 2) (h : t4gLam a = t4gLam a') : a = a' :=
  nodeSa_kappa_c_injective ha0 ha ha0' ha' h

/-- `λ` is real differentiable at every `0 < |a| < 1/2` with invertible derivative (the coordinate
form of Definition 2.12 (4), `nodeProp24_q_fderiv_bijective`). -/
theorem t4gLam_fderiv_bijective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (fun b => t4gLam b) =ᶠ[𝓝 a] (fun b => nodeSa_kappa (nodeDef212_cc b)) ∧
      DifferentiableAt ℝ (fun b => nodeSa_kappa (nodeDef212_cc b)) a ∧
      Bijective (fderiv ℝ (fun b => nodeSa_kappa (nodeDef212_cc b)) a) := by
  refine ⟨?_, nodeProp24_q_fderiv_bijective ha0 ha⟩
  filter_upwards [isOpen_ne.mem_nhds ha0] with b hb
  rw [t4gLam, nodeDef212_cc_of_ne hb]

/-- `κ` is holomorphic with nonzero derivative at `c(a)`. -/
theorem t4gLam_kappa_holomorphic (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    DifferentiableAt ℂ nodeSa_kappa (nodeSa_c a) ∧ deriv nodeSa_kappa (nodeSa_c a) ≠ 0 :=
  nodeProp24_deriv_kappa (by linarith [nodeSa_norm_c_lt ha0 ha])

/-- **`S_a` is the normal form `S(λ(a))` of the smooth chart** (by definition). -/
theorem t4gDom_eq (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_surf a ha0 ha = torus4Dom torus4ΛStd torus4ΛStd_spec ⟨t4gLam a, t4gLam_mem ha0 ha⟩ :=
  rfl

end Lam

/-! ## 2. Objects of the nodal chart `12 | 34` and of the smooth chart -/

section Obj

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

/-- Two stable maps with the same domain and the same map are equal. -/
lemma t4g_stableMap_eq {α β : StableMap om m k d} (hd : α.dom = β.dom) (hu : HEq α.u β.u) :
    α = β := by
  obtain ⟨d₁, u₁, _, _, _, _, _, _⟩ := α
  obtain ⟨d₂, u₂, _, _, _, _, _, _⟩ := β
  dsimp only at hd hu
  subst hd
  obtain rfl := eq_of_heq hu
  rfl

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} (c : T4gNode L)

/-- The parameter set `O_q` of the nodal chart with the data `c`. -/
abbrev t4gOQ : Type := saQCore c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG
  Neck.isCutoff_stdCutoff

variable {L hsq hskew c}

/-- **For `a ≠ 0`, the object `Ψ_{12|34}(p)` is the object `Ψ_sm(λ(a), ξ)` of the smooth chart
for every `ξ ∈ E₀` with `π ∘ ξ = u_p`.** -/
theorem t4g_node_eq_smooth (p : t4gOQ L hsq c) (ha0 : p.1.1 ≠ 0) (x : (secSc As δs h0s hmonos) 0)
    (hx : torusPi L ∘ torusEta x = nodeQ_u c.q Neck.stdCutoff p.1.1 (saQEta p)) :
    t4nObj (torusOmega L J₀ hsq hskew) (Equiv.refl (Fin 4)) p =
      torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew
        ⟨t4gLam p.1.1, t4gLam_mem ha0 (saQCore_half p)⟩ x (nodeWeights 0) := by
  unfold t4nObj saQObj
  rw [dif_neg ha0]
  exact t4g_stableMap_eq rfl (heq_of_eq hx.symm)

/-- **The isomorphisms between the two charts**: `Ψ_{12|34}(p) ≅ Ψ_sm(κ, ξ)` iff `a ≠ 0`,
`κ = λ(a)` and `π ∘ ξ = u_p`.  Over `a = 0` the domain has a node and the normal forms do not
(`nodeDef212_sph_not_iso_twoSpheres`); over `a ≠ 0` an isomorphism `S(λ(a)) → S(κ)` fixes
`e₀, -e₂, e₂`, so it is the identity and `κ = λ(a)` (`nodeDef212_sph_iso_eq`). -/
theorem t4g_node_iso_smooth (p : t4gOQ L hsq c) (κ : torus4ΛStd) (x : (secSc As δs h0s hmonos) 0) :
    Nonempty (StableMap.Iso (t4nObj (torusOmega L J₀ hsq hskew) (Equiv.refl (Fin 4)) p)
      (torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew κ x (nodeWeights 0))) ↔
      ∃ ha0 : p.1.1 ≠ 0, κ = ⟨t4gLam p.1.1, t4gLam_mem ha0 (saQCore_half p)⟩ ∧
        torusPi L ∘ torusEta x = nodeQ_u c.q Neck.stdCutoff p.1.1 (saQEta p) := by
  constructor
  · rintro ⟨f⟩
    by_cases ha0 : p.1.1 = 0
    · exfalso
      have key : ∀ α : StableMap (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0),
          α = saQObj (torusOmega L J₀ hsq hskew) p → α.dom = twoSpheres := by
        rintro _ rfl
        unfold saQObj
        rw [dif_pos ha0]
        rfl
      have hd : (t4nObj (torusOmega L J₀ hsq hskew) (Equiv.refl (Fin 4)) p).dom = twoSpheres :=
        key _ rfl
      have g := f.symm.φ
      rw [hd] at g
      exact nodeDef212_sph_not_iso_twoSpheres (h0 := (torus4ΛStd_spec κ.1 κ.2).1)
        (h1 := (torus4ΛStd_spec κ.1 κ.2).2) g
    · refine ⟨ha0, ?_⟩
      have e : saQObj (torusOmega L J₀ hsq hskew) p = nodeQHGluedSa 3 _ Neck.isCutoff_stdCutoff
          le_rfl c.q (saQEta_spec p).2.2.2 (saQ_small p) p.1.1 ha0 (saQCore_half p) := by
        unfold saQObj
        rw [dif_neg ha0]
      have key : ∀ α : StableMap (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0),
          α = nodeQHGluedSa 3 _ Neck.isCutoff_stdCutoff le_rfl c.q (saQEta_spec p).2.2.2
            (saQ_small p) p.1.1 ha0 (saQCore_half p) →
          StableMap.Iso (α.relabelMarked (Equiv.refl _))
            (torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew κ x (nodeWeights 0)) →
          κ = ⟨t4gLam p.1.1, t4gLam_mem ha0 (saQCore_half p)⟩ ∧
            torusPi L ∘ torusEta x = nodeQ_u c.q Neck.stdCutoff p.1.1 (saQEta p) := by
        rintro _ rfl f
        have φ : (torus4Dom torus4ΛStd torus4ΛStd_spec
            ⟨t4gLam p.1.1, t4gLam_mem ha0 (saQCore_half p)⟩).Iso
            (torus4Dom torus4ΛStd torus4ΛStd_spec κ) := f.φ
        have hκ := torus4Dom_iso_eq φ
        have hid : ∀ z, f.φ.φ z = z := fun z =>
          torus4Dom_iso_apply (hΛ := torus4ΛStd_spec)
            (κ := ⟨t4gLam p.1.1, t4gLam_mem ha0 (saQCore_half p)⟩) (κ' := κ) f.φ z
        refine ⟨hκ.symm, funext fun z => ?_⟩
        have h := f.comm z
        rw [hid z] at h
        exact h
      exact key _ e f
  · rintro ⟨ha0, rfl, hx⟩
    rw [t4g_node_eq_smooth p ha0 x hx]
    exact ⟨StableMap.Iso.refl _⟩

end Obj

/-! ## 3. The transition set and the local transition property for the pair -/

section Trans

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L) (j : Fin N)

local notation "OQ" => t4gOQ L hsq (c j)

local notation "PN" => t4gZPsi L hsq hskew As δs h0s hmonos c (some (0, j))
local notation "PS" => t4gZPsi L hsq hskew As δs h0s hmonos c none

lemma t4gSigma_zero : t4gSigma 0 = Equiv.refl (Fin 4) := rfl

/-- **The transition set `M(Ψ_{12|34, q_j}, Ψ_sm)`** in the coordinates of the two charts:
`(p, (κ, [ξ]))` lies in it iff `a ≠ 0`, `κ = λ(a)` and `π ∘ ξ = u_p`. -/
theorem t4g_transSet_node_sm (p : OQ) (κ : torus4ΛStd) (x : (secSc As δs h0s hmonos) 0) :
    (∃ h : (PN).Trans (PS), h.src = ULift.up p ∧
        h.tgt = ((κ, ULift.up (QuotientAddGroup.mk x)) : Torus4O torus4ΛStd L As δs h0s hmonos)) ↔
      ∃ ha0 : p.1.1 ≠ 0, κ = ⟨t4gLam p.1.1, t4gLam_mem ha0 (saQCore_half p)⟩ ∧
        torusPi L ∘ torusEta x = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p) :=
  (t4g_trans_exists_iff (Φ := PN) (Φ' := PS) (ULift.up p)
    ((κ, ULift.up (QuotientAddGroup.mk x)) : Torus4O torus4ΛStd L As δs h0s hmonos)).trans
    (t4g_node_iso_smooth (c := c j) p κ x)

/-- **The transition map** `p ↦ (λ(a), [ξ_p])` for a choice of lifts `ξ` (a base point over
`a = 0`, where there is no transition). -/
def t4gTau (ξ : OQ → (secSc As δs h0s hmonos) 0) (p : ULift.{1} OQ) :
    Torus4O torus4ΛStd L As δs h0s hmonos :=
  if h : p.down.1.1 = 0 then
    (⟨2, show (2 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 1 by norm_num⟩, ULift.up 0)
  else (⟨t4gLam p.down.1.1, t4gLam_mem h (saQCore_half p.down)⟩,
    ULift.up (QuotientAddGroup.mk (ξ p.down)))

/-- The region `a ≠ 0` of `O_q`. -/
def t4gV : Set (ULift.{1} OQ) := {p | p.down.1.1 ≠ 0}

/-- **The analytic statement for the pair `(Ψ_{12|34, q_j}, Ψ_sm)`** (Theorem 3.13 for the pair:
Lemma 3.17 on `a ≠ 0` with Theorem 2.55 and its corollary): there is a lift
`ξ_p ∈ E₀ = H^{3,δ₀}(S², E)` of `u_p = π ∘ (φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹)` for every `a ≠ 0`,
such that `p ↦ (λ(a), [ξ_p])` is an sc-diffeomorphism of `{a ≠ 0} ⊂ O_q` onto an open subset of
`ℂ \ {0, 1} × E₀ / Λ'`. -/
def T4gNodeSmSc : Prop :=
  ∃ (ξ : OQ → (secSc As δs h0s hmonos) 0)
    (g : Torus4O torus4ΛStd L As δs h0s hmonos → ULift.{1} OQ),
    (∀ p : OQ, p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p)) ∧
    (saQPoly (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG
      Neck.isCutoff_stdCutoff).IsScDiffeoOn (torus4Poly torus4ΛStd L As δs h0s hmonos)
      (t4gTau L hsq As δs h0s hmonos c j ξ) g (t4gV L hsq c j)
      (t4gTau L hsq As δs h0s hmonos c j ξ '' t4gV L hsq c j)

variable {L hsq hskew As δs h0s hmonos c j}

/-- The object of the smooth chart at `τ(p)` is the object of the nodal chart at `p`. -/
lemma t4g_obj_tau {ξ : OQ → (secSc As δs h0s hmonos) 0}
    (hξ : ∀ p : OQ, p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p))
    (p : ULift.{1} OQ) (hp : p ∈ t4gV L hsq c j) :
    ((PS).obj (t4gTau L hsq As δs h0s hmonos c j ξ p)).1 = ((PN).obj p).1 := by
  have hp' : p.down.1.1 ≠ 0 := hp
  have e : t4gTau L hsq As δs h0s hmonos c j ξ p =
      (⟨t4gLam p.down.1.1, t4gLam_mem hp' (saQCore_half p.down)⟩,
        ULift.up (QuotientAddGroup.mk (ξ p.down))) := by
    unfold t4gTau
    rw [dif_neg hp']
  rw [e]
  exact (t4g_node_eq_smooth (hskew := hskew) p.down hp' (ξ p.down) (hξ p.down hp')).symm

/-- An sc-diffeomorphism `U → V` is one onto `f(U)`. -/
lemma t4g_isScDiffeoOn_image {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X} {P' : MPolyfold Y}
    {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y} (h : P.IsScDiffeoOn P' f g U V) :
    P.IsScDiffeoOn P' f g U (f '' U) :=
  h.image_eq.symm ▸ h

/-- A point of `Λ₀ × E₀ / Λ'` is `(κ, [ξ])`. -/
lemma t4g_torus4O_mk (z : Torus4O torus4ΛStd L As δs h0s hmonos) :
    ∃ (κ : torus4ΛStd) (x : (secSc As δs h0s hmonos) 0),
      z = (κ, ULift.up (QuotientAddGroup.mk x)) := by
  obtain ⟨κ, ⟨w⟩⟩ := z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  exact ⟨κ, x, rfl⟩

/-- **The local transition property of `(Ψ_{12|34, q_j}, Ψ_sm)` from `T4gNodeSmSc`.** -/
theorem t4g_localTrans_node_sm (H : T4gNodeSmSc L hsq As δs h0s hmonos c j) :
    T4gLocalTrans _ _ (PN) (PS) := by
  obtain ⟨ξ, g, hξ, hd⟩ := H
  have : Subsingleton (PS).G := t4g_hG L hsq hskew As δs h0s hmonos c none
  intro h
  have hiso := (t4g_trans_exists_iff h.src h.tgt).1 ⟨h, rfl, rfl⟩
  obtain ⟨κ, x, hz⟩ := t4g_torus4O_mk h.tgt
  have hiso' : Nonempty (StableMap.Iso (t4nObj (torusOmega L J₀ hsq hskew) (Equiv.refl (Fin 4))
      h.src.down) (torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew κ x
        (nodeWeights 0))) := by
    rw [hz] at hiso
    exact hiso
  obtain ⟨ha0, -, -⟩ := (t4g_node_iso_smooth h.src.down κ x).1 hiso'
  have hV : h.src ∈ t4gV L hsq c j := ha0
  have hobj : ∀ q ∈ t4gV L hsq c j, Nonempty (StableMap.Iso ((PN).obj q).1
      ((PS).obj (t4gTau L hsq As δs h0s hmonos c j ξ q)).1) := fun q hq => by
    rw [t4g_obj_tau (hskew := hskew) hξ q hq]
    exact ⟨StableMap.Iso.refl _⟩
  refine ⟨t4gV L hsq c j, t4gTau L hsq As δs h0s hmonos c j ξ, g, hd.isOpen_source, hV, ?_,
    hobj, hd⟩
  have e := t4g_trans_eq_of_src (a := t4gTr h.src _ (hobj h.src hV).some) (b := h) rfl
  rw [← e]
  rfl

/-- **The local transition property of `(Ψ_sm, Ψ_{12|34, q_j})` from `T4gNodeSmSc`**: the
inverse `g` on the image of `{a ≠ 0}`. -/
theorem t4g_localTrans_sm_node (H : T4gNodeSmSc L hsq As δs h0s hmonos c j) :
    T4gLocalTrans _ _ (PS) (PN) := by
  obtain ⟨ξ, g, hξ, hd⟩ := H
  set τ := t4gTau L hsq As δs h0s hmonos c j ξ
  have : Subsingleton (PS).G := t4g_hG L hsq hskew As δs h0s hmonos c none
  intro h
  have hiso := (t4g_trans_exists_iff h.src h.tgt).1 ⟨h, rfl, rfl⟩
  obtain ⟨κ, x, hz⟩ := t4g_torus4O_mk h.src
  have hiso' : Nonempty (StableMap.Iso (t4nObj (torusOmega L J₀ hsq hskew) (Equiv.refl (Fin 4))
      h.tgt.down) (torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew κ x
        (nodeWeights 0))) := by
    rw [hz] at hiso
    obtain ⟨f⟩ := hiso
    exact ⟨f.symm⟩
  obtain ⟨ha0, -, -⟩ := (t4g_node_iso_smooth h.tgt.down κ x).1 hiso'
  have hV : h.tgt ∈ t4gV L hsq c j := ha0
  -- `s(h) = τ(t(h))`: both are sources of elements of `M(Ψ_sm, Ψ_sm)` with the same target.
  have hsrc : h.src = τ h.tgt := by
    have hobj := t4g_obj_tau (hskew := hskew) hξ h.tgt hV
    have f : StableMap.Iso ((PS).obj h.src).1 ((PS).obj (τ h.tgt)).1 := by
      rw [hobj]
      exact (t4g_trans_exists_iff h.src h.tgt).1 ⟨h, rfl, rfl⟩ |>.some
    have e := t4g_trans_eq_of_src (Φ := PS) (Φ' := PS) (a := t4gTr h.src _ f)
      (b := (PS).hat (1, h.src)) rfl
    have e' := congrArg GroupoidStr.TransitionSet.tgt e
    change τ h.tgt = (1 : (PS).G) • h.src at e'
    rw [one_smul] at e'
    exact e'.symm
  refine ⟨τ '' t4gV L hsq c j, g, τ, hd.isOpen_target, ⟨h.tgt, hV, hsrc.symm⟩, ?_,
    fun q hq => ?_, ?_⟩
  · rw [hsrc]
    exact hd.left_inv _ hV
  · obtain ⟨p, hp, rfl⟩ := hq
    rw [hd.left_inv p hp, t4g_obj_tau (hskew := hskew) hξ p hp]
    exact ⟨StableMap.Iso.refl _⟩
  · exact t4g_isScDiffeoOn_image hd.symm

end Trans

end GWMemoir
