import GWMemoir.Torus4Gamma3
import GWMemoir.Torus4NodeFibRepSa
import GWMemoir.Torus4NodeFibRepZero

/-!
# The solution set of `∂̄_{J₀}` on `Z_{0,4}(T^{2n})`: the constant maps, `T^{2n} × M̄_{0,4}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8: the
solution set is the set of classes of `J`-holomorphic objects, `memoir_theorem_1_11`) and Theorem
1.12 (p. 9, compactness of the solution set), for the flat torus `T^{2n} = E/Λ` with `J = J₀`,
genus `0`, four marked points and class `0`.

**The zeros are the constant maps.**  Every object of the family is `π ∘ f` with `f` into `E`:
on the smooth chart `f = ξ` on `S(κ)`, on a nodal chart over `a ≠ 0` the glued map on `S_a`, over
`a = 0` the map `φ_q(q) + η` on `S² ⊔ S²`.  Then `∂̄_{J₀}(π ∘ f) = ½(df + J₀ ∘ df ∘ j)`
(`t4ns_dbar_pi`), and a `J₀`-holomorphic `f` is constant: Liouville in a chart of `S²` on each
sphere (`eq_const_of_holo_off_pt2`), the matching condition at the node for `a = 0`
(`eq_const_of_isFormRep_zero`).  The area is `0` throughout (class `0`).

**`|S| ≅ T^{2n} × S²` through `(ev₁, γ)`.**  Two constant objects with the same value and the same
cross-ratio are isomorphic (the cross-ratio separates the domains, `t4γDom_inj`, and the maps are
constant).  Every `(x, w)`, `w` not an end, is attained on the smooth chart; the ends are
attained when the nodal charts at `a = 0` reach the constant map at `x` (`T4γEndCover`).

## What is formalized

* `t4γ_sphere_const`: on `S(κ)` (and so on `S_a`), a `C¹` map `f : S² → E` with
  `∂̄_{J₀} f = 0` is constant.
* **`t4γ_node_const_of_hol`**: the objects of every nodal chart (any relabelling) solving
  `∂̄_{J₀} = 0` are constant, over `a = 0` and over `a ≠ 0`.
* **`t4γ_hol_iff_const`**: an object of `Z_{0,4}(T^{2n})` is `J₀`-holomorphic iff its map is
  constant.
* `t4γEv1Obj`, `t4γEv1`; **`t4γ_sol_iso`**: constant objects with the same `(ev₁, γ)` are
  isomorphic; **`t4γ_sol_injOn`**: `(ev₁, γ)` is injective on the solution set `S ⊆ |Z|`;
  **`t4γ_sol_sm`**: every `(x, w)` with `w` not an end is the value at a solution of the smooth
  chart; `T4γEndCover`, **`t4γ_sol_surjOn`**, **`t4γ_sol_bijOn`**: `(ev₁, γ) : S → T^{2n} × S²`
  is a bijection when the nodal charts reach the constants at `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Holomorphic maps into the torus are constant -/

section Const

lemma t4γ_hJ {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (w : E) :
    J₀ (J₀ w) = -w := by
  have := congrArg (fun T : E →L[ℝ] E => T w) hsq
  simpa using this

/-- **On `S(κ)`, a `C¹` map `f : S² → E` with `∂̄_{J₀} f = 0` is constant** (Liouville in the
chart `σ₁`, `eq_const_of_holo_off_pt2`). -/
theorem t4γ_sphere_const {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    {κ : ℂ} {h0 : κ ≠ 0} {h1 : κ ≠ 1} {f : S2 → E} (hc : Continuous f)
    (hd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 f)
    (h : projF J₀ (dForm (X := nodeDef212_sph κ h0 h1) f) = 0) (y : S2) : f y = f (pt 2) := by
  have hh : ∀ y, y ≠ pt 2 → ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y (jStdMap y w) =
      J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y w) := by
    intro y _ w
    have h1 := congrArg (fun ξ : Form E (nodeDef212_sph κ h0 h1) => ξ y w) h
    set D : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y with hD
    have h' : (1 / 2 : ℝ) • (D w + J₀ (D (jStdMap y w))) = 0 := h1
    have h2 : D w + J₀ (D (jStdMap y w)) = 0 := by
      rcases smul_eq_zero.1 h' with h'' | h''
      · norm_num at h''
      · exact h''
    have h3 := congrArg J₀ h2
    rw [map_add, t4γ_hJ hsq, map_zero, add_comm] at h3
    exact neg_add_eq_zero.1 h3
  exact eq_const_of_holo_off_pt2 hc (fun y _ => (hd y).mdifferentiableAt one_ne_zero) J₀
    (t4γ_hJ hsq) hh y

end Const

/-! ## 2. The nodal charts -/

section Node

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (om : SymplecticForm E (TorusQ L)) (q : TorusQ L)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (σ : Equiv.Perm (Fin 4))

local notation "JN" => torus4NodeJ J₀ hsq
local notation "OQ" => saQCore q JN hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff

/-- **The `J₀`-holomorphic objects of a nodal chart are constant maps**, over `a = 0` and over
`a ≠ 0`, for every relabelling `σ` of the marked points. -/
theorem t4γ_node_const_of_hol (p : OQ) (h : (t4nObj om σ p).IsHolomorphic (torusJ L J₀ hsq)) :
    ∃ x, (t4nObj om σ p).u = fun _ => x := by
  have hd : (saQObj om p).dbar (torusJ L J₀ hsq) = 0 := funext h
  change ∃ x, (saQObj om p).u = fun _ => x
  obtain ⟨hcs, hm, hr, hsob⟩ := saQEta_spec p
  set η := saQEta p
  by_cases hp : p.1.1 = 0
  · have e : saQObj om p = nodeQHGlued0 3 om le_rfl q hsob hδ0 (hδ 0).le (saQ_small p)
        (saU_match hm) := by
      rw [saQObj, dif_pos hp]
    have key : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGlued0 3 om le_rfl q hsob hδ0
        (hδ 0).le (saQ_small p) (saU_match hm) → α.dbar (torusJ L J₀ hsq) = 0 →
        projF J₀ (dForm η) = 0 := by
      rintro _ rfl h'
      exact (t4nz_dbar_glued0 L hsq q hsob.1).symm.trans h'
    have h0' := key _ e hd
    have hrep := isFormRep_linOpN twoSpheres_chartsOnto hsm G hcs hr J₀
    have hz : linOpN twoSpheres_chartsOnto G δ h0 hmono J₀ p.1.2.1 = 0 := by
      have hrep' := hrep
      rw [h0'] at hrep'
      exact IsFormRep.unique hrep' isFormRep_zero
    rw [hz] at hrep
    obtain ⟨hconst, -⟩ := eq_const_of_isFormRep_zero JN hsm hcs hm hr hrep
    have key2 : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGlued0 3 om le_rfl q hsob hδ0
        (hδ 0).le (saQ_small p) (saU_match hm) → ∃ x, α.u = fun _ => x := by
      rintro _ rfl
      refine ⟨torusPi L (nodeQ_c q + η (Sum.inl (pt 2))), ?_⟩
      change nodeQ_glued0 q η = _
      rw [torus4Node_glued0]
      funext z
      rw [hconst]
    exact key2 _ e
  · have ha := saQCore_half p
    obtain ⟨-, -, hfc, -⟩ :=
      (memoir_glued_regular_node_sob isCutoff_stdCutoff (nodeQ_c q) hsob).2 p.1.1 hp ha
    set f := nodeSec_u stdCutoff p.1.1 (nodeQ_c q) η
    have e : saQObj om p = nodeQHGluedSa 3 om isCutoff_stdCutoff le_rfl q hsob (saQ_small p)
        p.1.1 hp ha := by
      rw [saQObj, dif_neg hp]
    have hC1 := areaH_contMDiff_u isCutoff_stdCutoff le_rfl hp ha (nodeQ_c q) hsob
    have key : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGluedSa 3 om isCutoff_stdCutoff le_rfl q
        hsob (saQ_small p) p.1.1 hp ha → α.dbar (torusJ L J₀ hsq) = 0 →
          ∃ x, α.u = fun _ => x := by
      rintro _ rfl h'
      have hf0 : projF J₀ (dForm (X := nodeSa_surf p.1.1 hp ha) f) = 0 :=
        (t4ns_dbar_sa L hsq q hp ha hfc).symm.trans h'
      have hconst := t4γ_sphere_const hsq (κ := t4gLam p.1.1) (h0 := t4gLam_ne_zero hp ha)
        (h1 := t4gLam_ne_one hp ha) hfc hC1 hf0
      refine ⟨torusPi L (f (pt 2)), ?_⟩
      change nodeQ_u q stdCutoff p.1.1 η = _
      rw [torus4Node_gluedSa L q stdCutoff p.1.1 η]
      funext y
      exact congrArg (torusPi L) (hconst y)
    exact key _ e hd

end Node

/-! ## 3. The holomorphic objects of `Z_{0,4}(T^{2n})` -/

section Sol

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "ZC" => t4gZCat L hsq hskew As δs h0s hmonos c
local notation "JT" => torusJ L J₀ hsq

/-- **An object of `Z_{0,4}(T^{2n})` solves `∂̄_{J₀} = 0` iff its map is constant** (memoir
Theorem 1.11 identifies the solution set with the classes of these objects). -/
theorem t4γ_hol_iff_const (α : (ZC).Obj) :
    α.1.IsHolomorphic (JT) ↔ ∃ x, α.1.u = fun _ => x := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ y => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 α.2
    rcases i with _ | ⟨s, j⟩
    · obtain ⟨⟨κ, x⟩, hx⟩ := hi
      have key : ∀ β : StableMap (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0),
          β = torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew κ x (nodeWeights 0) →
          β.IsHolomorphic (JT) → ∃ y, β.u = fun _ => y := by
        rintro _ rfl hβ
        have hd := t4ns_dbar_pi L hsq (torus4Dom torus4ΛStd torus4ΛStd_spec κ)
          (torusEta_continuous x)
        have hf0 : projF J₀ (dForm (X := torus4Dom torus4ΛStd torus4ΛStd_spec κ)
            (torusEta x)) = 0 := hd.symm.trans (funext hβ)
        have hconst := t4γ_sphere_const hsq (κ := (κ : ℂ)) (h0 := (torus4ΛStd_spec κ κ.2).1)
          (h1 := (torus4ΛStd_spec κ κ.2).2) (torusEta_continuous x) (torusEta_contMDiff x) hf0
        refine ⟨torusPi L (torusEta x (pt 2)), funext fun y => ?_⟩
        exact congrArg (torusPi L) (hconst y)
      exact key _ hx.symm h
    · obtain ⟨p, hp⟩ := hi
      have key : ∀ β : StableMap (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0),
          β = t4nObj (torusOmega L J₀ hsq hskew) (t4gSigma s) p →
          β.IsHolomorphic (JT) → ∃ y, β.u = fun _ => y := by
        rintro _ rfl hβ
        exact t4γ_node_const_of_hol L hsq _ (c j).q (c j).hsm (c j).G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
          nodeWeights_spec.1 (c j).hG (t4gSigma s) p hβ
      exact key _ hp.symm h
  · change α.1.dom.dbar (JT) α.1.u y = 0
    rw [hx]
    exact α.1.dom.dbar_const (JT) x y

/-- **`ev₁`**: the value at the first marked point. -/
def t4γEv1Obj (α : (ZC).Obj) : TorusQ L := α.1.u (α.1.dom.marked 0)

/-- `ev₁` is constant along the morphisms of `Z` (as in `evObj_src_eq_tgt`). -/
lemma t4γEv1Obj_mor (φ : (ZC).Mor) :
    t4γEv1Obj L hsq hskew As δs h0s hmonos c ((ZC).toGroupoidStr.src φ) =
      t4γEv1Obj L hsq hskew As δs h0s hmonos c ((ZC).toGroupoidStr.tgt φ) := by
  have h := ((subLabel _ _).iso φ).comm
    (((subLabel _ _).obj ((ZC).toGroupoidStr.src φ)).dom.marked 0)
  rw [((subLabel _ _).iso φ).φ.marked 0] at h
  exact h.symm

/-- `ev₁` on `|Z|`, the first component of `ev` (`evOrbit`). -/
def t4γEv1 : (ZC).OrbitSpace → TorusQ L :=
  Quotient.lift (t4γEv1Obj L hsq hskew As δs h0s hmonos c) (by
    rintro _ _ ⟨φ, rfl, rfl⟩
    exact t4γEv1Obj_mor L hsq hskew As δs h0s hmonos c φ)

@[simp] lemma t4γEv1_π (α : (ZC).Obj) :
    t4γEv1 L hsq hskew As δs h0s hmonos c ((ZC).toGroupoidStr.π α) =
      t4γEv1Obj L hsq hskew As δs h0s hmonos c α := rfl

/-- **The solution set** `S ⊆ |Z|`: the classes of the `J₀`-holomorphic objects. -/
def t4γSol : Set (ZC).OrbitSpace :=
  (ZC).toGroupoidStr.π '' {α | α.1.IsHolomorphic (JT)}

/-- **`(ev₁, γ) : |Z| → T^{2n} × S²`.** -/
def t4γEvGamma (z : (ZC).OrbitSpace) : TorusQ L × S2 :=
  (t4γEv1 L hsq hskew As δs h0s hmonos c z, t4γOrbit L hsq hskew As δs h0s hmonos c z)

variable {L hsq hskew As δs h0s hmonos c}

/-- **Two solutions with the same `(ev₁, γ)` are isomorphic**: the cross-ratio separates the
domains (`t4γDom_inj`), and both maps are the constant `ev₁`. -/
theorem t4γ_sol_iso {α β : (ZC).Obj} (hα : α.1.IsHolomorphic (JT))
    (hβ : β.1.IsHolomorphic (JT))
    (he : t4γEv1Obj L hsq hskew As δs h0s hmonos c α = t4γEv1Obj L hsq hskew As δs h0s hmonos c β)
    (hg : t4γObj L hsq hskew As δs h0s hmonos c α = t4γObj L hsq hskew As δs h0s hmonos c β) :
    Nonempty (StableMap.Iso α.1 β.1) := by
  obtain ⟨f⟩ := t4γDom_inj (t4γ_isDom α) (t4γ_isDom β) hg
  obtain ⟨x, hx⟩ := (t4γ_hol_iff_const L hsq hskew As δs h0s hmonos c α).1 hα
  obtain ⟨y, hy⟩ := (t4γ_hol_iff_const L hsq hskew As δs h0s hmonos c β).1 hβ
  have hxy : x = y := by
    have h1 : t4γEv1Obj L hsq hskew As δs h0s hmonos c α = x := congrFun hx _
    have h2 : t4γEv1Obj L hsq hskew As δs h0s hmonos c β = y := congrFun hy _
    rw [← h1, ← h2, he]
  exact ⟨⟨f, fun z => by rw [hx, hy, hxy]⟩⟩

/-- **`(ev₁, γ)` is injective on the solution set** `S ⊆ |Z|`. -/
theorem t4γ_sol_injOn :
    InjOn (t4γEvGamma L hsq hskew As δs h0s hmonos c) (t4γSol L hsq hskew As δs h0s hmonos c) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h
  have he : t4γEv1Obj L hsq hskew As δs h0s hmonos c α =
      t4γEv1Obj L hsq hskew As δs h0s hmonos c β := congrArg Prod.fst h
  have hg : t4γObj L hsq hskew As δs h0s hmonos c α =
      t4γObj L hsq hskew As δs h0s hmonos c β := congrArg Prod.snd h
  obtain ⟨f⟩ := t4γ_sol_iso hα hβ he hg
  exact (ZC).toGroupoidStr.π_eq_π_iff.2 ⟨⟨⟨α.1, β.1, f⟩, α.2, β.2⟩, rfl, rfl⟩

/-- The class of the constant map `π e` on `S(κ)`, an object of the smooth chart. -/
def t4γSmCst (κ : torus4ΛStd) (e : E) : (ZC).Obj :=
  ⟨torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew κ (cstSc0 (A := As) δs h0s hmonos e)
    (nodeWeights 0), mem_iUnion.2 ⟨none, ⟨(κ, cstSc0 (A := As) δs h0s hmonos e), rfl⟩⟩⟩

lemma t4γSmCst_u (κ : torus4ΛStd) (e : E) :
    (t4γSmCst (L := L) (hsq := hsq) (hskew := hskew) (As := As) (δs := δs) (h0s := h0s)
      (hmonos := hmonos) (c := c) κ e).1.u = fun _ => torusPi L e := by
  change torusPi L ∘ torusEta (cstSc0 (A := As) δs h0s hmonos e) = _
  rw [torusEta_cst]
  rfl

/-- **Every `(x, w)` with `w` not an end is `(ev₁, γ)` of a solution of the smooth chart**:
the constant map `x` on `S(χ(w))`. -/
theorem t4γ_sol_sm (x : TorusQ L) {w : S2} (hw : ∀ s, w ≠ t4γEnd s) :
    ∃ α : (ZC).Obj, α.1.IsHolomorphic (JT) ∧
      t4γEv1Obj L hsq hskew As δs h0s hmonos c α = x ∧
      t4γObj L hsq hskew As δs h0s hmonos c α = w := by
  have h2 : w ≠ -pt 2 := hw 1
  have hwc : nodeU_chart.symm (nodeU_chart w) = w := nodeSa_chi_symm_chi h2
  have h0 : nodeU_chart w ≠ 0 := fun h => hw 0 (by
    rw [← hwc, h]; exact nodeSa_chi_symm_zero)
  have h1 : nodeU_chart w ≠ 1 := fun h => hw 2 (by
    rw [← hwc, h]; exact nodeSa_chi_symm_one)
  set κ : torus4ΛStd := ⟨nodeU_chart w, h0, h1⟩
  refine ⟨t4γSmCst (L := L) (hsq := hsq) (hskew := hskew) (As := As) (δs := δs) (h0s := h0s)
    (hmonos := hmonos) (c := c) κ (torusLift L x), ?_, ?_, ?_⟩
  · exact (t4γ_hol_iff_const L hsq hskew As δs h0s hmonos c _).2 ⟨_, t4γSmCst_u κ _⟩
  · change (t4γSmCst (L := L) (hsq := hsq) (hskew := hskew) (As := As) (δs := δs) (h0s := h0s)
      (hmonos := hmonos) (c := c) κ (torusLift L x)).1.u _ = x
    rw [t4γSmCst_u]
    exact torus_pi_lift L x
  · exact (t4γDom_sm κ).trans hwc

variable (L hsq hskew c) in
/-- **The nodal charts reach the constant maps at `a = 0`**: for every `x ∈ T^{2n}` some nodal
chart has a point over `a = 0` whose object is the constant map `x`. -/
def T4γEndCover : Prop :=
  ∀ x : TorusQ L, ∃ (j : Fin N) (p : t4gOQ L hsq (c j)), p.1.1 = 0 ∧
    (saQObj (torusOmega L J₀ hsq hskew) p).u = fun _ => x

variable (L hsq hskew As δs h0s hmonos c) in
/-- **`(ev₁, γ)` maps the solution set onto `T^{2n} × S²`**, given that the nodal charts reach
the constant maps at `a = 0`. -/
theorem t4γ_sol_surjOn (hcov : T4γEndCover L hsq hskew c) :
    SurjOn (t4γEvGamma L hsq hskew As δs h0s hmonos c) (t4γSol L hsq hskew As δs h0s hmonos c)
      univ := by
  rintro ⟨x, w⟩ -
  by_cases hw : ∀ s, w ≠ t4γEnd s
  · obtain ⟨α, hα, he, hg⟩ := t4γ_sol_sm (L := L) (hsq := hsq) (hskew := hskew) (As := As)
      (δs := δs) (h0s := h0s) (hmonos := hmonos) (c := c) x hw
    exact ⟨_, ⟨α, hα, rfl⟩, Prod.ext he hg⟩
  push Not at hw
  obtain ⟨s, rfl⟩ := hw
  obtain ⟨j, p, hp0, hpu⟩ := hcov x
  set α := (t4gPN L hsq hskew As δs h0s hmonos c s j).obj (ULift.up p)
  have hu : α.1.u = fun _ => x := hpu
  refine ⟨_, ⟨α, (t4γ_hol_iff_const L hsq hskew As δs h0s hmonos c α).2 ⟨x, hu⟩, rfl⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · change α.1.u (α.1.dom.marked 0) = x
    rw [hu]
  · change t4γObj L hsq hskew As δs h0s hmonos c α = t4γEnd s
    rw [t4γ_node (ULift.up p)]
    change t4γNode s p.1.1 = t4γEnd s
    rw [hp0, t4γNode_zero]

variable (L hsq hskew As δs h0s hmonos c) in
/-- **`|S| ≅ T^{2n} × M̄_{0,4}`**: `(ev₁, γ)` is a bijection of the solution set of `∂̄_{J₀}` on
`Z_{0,4}(T^{2n})` onto `T^{2n} × S²`, given that the nodal charts reach the constants. -/
theorem t4γ_sol_bijOn (hcov : T4γEndCover L hsq hskew c) :
    BijOn (t4γEvGamma L hsq hskew As δs h0s hmonos c) (t4γSol L hsq hskew As δs h0s hmonos c)
      univ :=
  ⟨mapsTo_univ _ _, t4γ_sol_injOn, t4γ_sol_surjOn L hsq hskew As δs h0s hmonos c hcov⟩

end Sol

end GWMemoir
