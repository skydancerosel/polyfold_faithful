import GWMemoir.Bundle

/-!
# Strong bundle uniformizers over a single uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the
lifted families and Proposition 3.39), read through the 2021 book, Definitions 17.7.1–17.7.4.

This file is abstract: a GCT `C` with a polyfold construction `S` and a local uniformizer `Ψ`
with `Ψ ∈ F(α)` for every object `α`, every object of the form `Ψ(q)`, and `Ψ̂ : G × O → M(Ψ, Ψ)`
continuous.  The bundle side is given as a `G`-equivariant family of closed subspaces
`L(q) ⊂ F` of a Banach space, `q ∈ O` (`GwIsoBunRep`), and a strong bundle `p : K → O` on which
`G` acts by strong bundle maps covering the action on `O`, with fibres `K_q ≃L L(q)` intertwining
the two actions (`GwIsoBunData`).  The fibre of `W` over the object `Ψ(q)` is then `L(q)`.

* `gwIsoBun_q`, `gwIsoBun_g`: every object is `Ψ(q)` for one `q`, every morphism is `Ψ(g, q)`
  for one `g`; `g` is multiplicative (`gwIsoBun_g_comp`, `gwIsoBun_g_unit`).
* `gwIsoBun_mu`: the Banach functor `μ(Ψ(q)) = L(q)`, `μ(Ψ(g, q)) = g`;
  **`gwIsoBun_V`**: the vector bundle GCT (Definition 17.7.1), the topology of `|E|` being the
  one for which `|G ⋉ K| → |E|` is a homeomorphism.
* **`gwIsoBun_unif`**: the strong bundle uniformizer `Ψ̄ : G ⋉ K → E` (Definition 17.7.2);
  **`gwIsoBun_Fb`**: `F̄(α) = {Ψ̄}` (Definition 17.7.3).
* `gwIsoBun_transT_eq`: on the transition set, `t̄(a, k) = g ∗ k` for `a = Ψ̂(g, s(a))`;
  **`gwIsoBun_proposition_3_39`**: Proposition 3.39 (1) on the transition sets;
  **`gwIsoBun_hasBundleUniformizers`**: every object carries a strong bundle uniformizer.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor

universe u

/-! ## 1. Equivariant families of closed subspaces -/

section Rep

variable {C : GroupoidalCategory.{u}} (Ψ : C.Uniformizer) (F : Type u) [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A `G`-equivariant family of closed subspaces** `L(q) ⊂ F`, `q ∈ O`, with a linear action
of `G` on `F` mapping `L(q)` to `L(g ∗ q)`. -/
structure GwIsoBunRep where
  /-- The fibre `L(q)` over `q ∈ O`. -/
  L : Ψ.O → Submodule ℝ F
  isClosed_L : ∀ q, IsClosed (L q : Set F)
  /-- The action of `G` on `F`. -/
  act : Ψ.G → F →L[ℝ] F
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)
  act_mem : ∀ g q v, v ∈ L q → act g v ∈ L (g • q)

variable {Ψ F} (ρ : GwIsoBunRep Ψ F)

/-- `v ↦ g v` from `L(q)` to `L(q')`, `g ∗ q = q'`. -/
def gwIsoBun_actL (g : Ψ.G) {q q' : Ψ.O} (h : g • q = q') : ρ.L q →L[ℝ] ρ.L q' :=
  ((ρ.act g).comp (ρ.L q).subtypeL).codRestrict (ρ.L q') fun v => h ▸ ρ.act_mem g q v v.2

@[simp] theorem gwIsoBun_actL_apply (g : Ψ.G) {q q' : Ψ.O} (h : g • q = q') (v : ρ.L q) :
    (gwIsoBun_actL ρ g h v : F) = ρ.act g v := rfl

/-- `v ↦ g v` as a topological linear isomorphism `L(q) ≃L L(q')`, `g ∗ q = q'`. -/
def gwIsoBun_actE (g : Ψ.G) {q q' : Ψ.O} (h : g • q = q') : ρ.L q ≃L[ℝ] ρ.L q' :=
  ContinuousLinearEquiv.equivOfInverse (gwIsoBun_actL ρ g h)
    (gwIsoBun_actL ρ g⁻¹ (by rw [← h, inv_smul_smul]))
    (fun v => Subtype.ext (by
      change ρ.act g⁻¹ (ρ.act g v) = v
      rw [← ρ.act_mul, inv_mul_cancel, ρ.act_one]))
    (fun v => Subtype.ext (by
      change ρ.act g (ρ.act g⁻¹ v) = v
      rw [← ρ.act_mul, mul_inv_cancel, ρ.act_one]))

@[simp] theorem gwIsoBun_actE_apply (g : Ψ.G) {q q' : Ψ.O} (h : g • q = q') (v : ρ.L q) :
    (gwIsoBun_actE ρ g h v : F) = ρ.act g v := rfl

/-- `L(q) ≃L L(q')` for `q = q'`. -/
def gwIsoBun_castE {q q' : Ψ.O} (h : q = q') : ρ.L q ≃L[ℝ] ρ.L q' :=
  ContinuousLinearEquiv.equivOfInverse
    ((ρ.L q).subtypeL.codRestrict (ρ.L q') fun v => h ▸ v.2)
    ((ρ.L q').subtypeL.codRestrict (ρ.L q) fun v => h ▸ v.2)
    (fun _ => rfl) fun _ => rfl

@[simp] theorem gwIsoBun_castE_apply {q q' : Ψ.O} (h : q = q') (v : ρ.L q) :
    (gwIsoBun_castE ρ h v : F) = v := rfl

end Rep

/-- **The bundle data**: a strong bundle `p : K → O` with an action of `G` by strong bundle maps
covering the action on `O`, and topological linear isomorphisms `K_q ≃L L(q)` intertwining the
action on `K` with the action `ρ` on `F`. -/
structure GwIsoBunData {C : GroupoidalCategory.{u}} (Ψ : C.Uniformizer) (F : Type u)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The fibres `L(q) ⊂ F` and the action on `F`. -/
  rep : GwIsoBunRep Ψ F
  /-- The total space `K`. -/
  K : Type u
  [topK : TopologicalSpace K]
  [t2K : T2Space K]
  [paraK : ParacompactSpace K]
  /-- The projection `p : K → O`. -/
  p : K → Ψ.O
  [addK : ∀ q, AddCommGroup (p ⁻¹' {q})]
  [modK : ∀ q, Module ℝ (p ⁻¹' {q})]
  /-- The strong bundle structure of `p : K → O`. -/
  B : StrongBundle Ψ.P p
  [actK : MulAction Ψ.G K]
  p_smul : ∀ (g : Ψ.G) (k : K), p (g • k) = g • p k
  isStrongBundleMap_smul : ∀ g : Ψ.G, B.IsStrongBundleMap B (fun q => g • q) fun k => g • k
  /-- The fibre maps `K_q ≃L L(q)`. -/
  fiber : ∀ q, (p ⁻¹' {q}) ≃L[ℝ] rep.L q
  fiber_smul : ∀ (g : Ψ.G) (k : K),
    (fiber (p (g • k)) ⟨g • k, rfl⟩ : F) = rep.act g (fiber (p k) ⟨k, rfl⟩)

attribute [instance] GwIsoBunData.topK GwIsoBunData.t2K GwIsoBunData.paraK GwIsoBunData.addK
  GwIsoBunData.modK GwIsoBunData.actK

namespace GwIsoBunData

variable {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer} {F : Type u} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (D : GwIsoBunData Ψ F)

/-- The vector `ι(k) ∈ L(p k) ⊂ F` of `k ∈ K`. -/
def ι (k : D.K) : F := D.fiber (D.p k) ⟨k, rfl⟩

theorem ι_mem (k : D.K) : D.ι k ∈ D.rep.L (D.p k) := (D.fiber (D.p k) ⟨k, rfl⟩).2

theorem fiber_of_eq {q : Ψ.O} (k : D.K) (h : D.p k = q) : (D.fiber q ⟨k, h⟩ : F) = D.ι k := by
  subst h; rfl

theorem ι_smul (g : Ψ.G) (k : D.K) : D.ι (g • k) = D.rep.act g (D.ι k) := D.fiber_smul g k

theorem ext {k k' : D.K} (h1 : D.p k = D.p k') (h2 : D.ι k = D.ι k') : k = k' := by
  have e : D.fiber (D.p k') ⟨k, h1⟩ = D.fiber (D.p k') ⟨k', rfl⟩ :=
    Subtype.ext ((D.fiber_of_eq k h1).trans h2)
  exact congrArg Subtype.val ((D.fiber (D.p k')).injective e)

/-- The point `k ∈ K_q` with `ι(k) = v`. -/
def lift (q : Ψ.O) (v : D.rep.L q) : D.K := ((D.fiber q).symm v).1

theorem p_lift (q : Ψ.O) (v : D.rep.L q) : D.p (D.lift q v) = q := ((D.fiber q).symm v).2

theorem ι_lift (q : Ψ.O) (v : D.rep.L q) : D.ι (D.lift q v) = v := by
  rw [← D.fiber_of_eq _ (D.p_lift q v)]
  exact congrArg Subtype.val ((D.fiber q).apply_symm_apply v)

theorem continuous_lift (q : Ψ.O) : Continuous (D.lift q) :=
  continuous_subtype_val.comp (D.fiber q).symm.continuous

end GwIsoBunData

/-! ## 2. Objects and morphisms of a category with one uniformizer -/

section Single

variable {C : GCT.{u}} {Ψ : C.LocalUniformizer} (hsurj : ∀ α : C.Obj, ∃ q, Ψ.obj q = α)

/-- The point `q ∈ O` with `Ψ(q) = α`. -/
def gwIsoBun_q (α : C.Obj) : Ψ.O := (hsurj α).choose

theorem gwIsoBun_obj_q (α : C.Obj) : Ψ.obj (gwIsoBun_q hsurj α) = α := (hsurj α).choose_spec

theorem gwIsoBun_q_eq {α : C.Obj} {q : Ψ.O} (h : Ψ.obj q = α) : gwIsoBun_q hsurj α = q :=
  Ψ.injective_obj ((gwIsoBun_obj_q hsurj α).trans h.symm)

theorem gwIsoBun_exists_g (φ : C.Mor) :
    ∃ g : Ψ.G, g • gwIsoBun_q hsurj (C.toGroupoidStr.src φ) =
      gwIsoBun_q hsurj (C.toGroupoidStr.tgt φ) ∧
      Ψ.mor (g, gwIsoBun_q hsurj (C.toGroupoidStr.src φ)) = φ :=
  Ψ.exists_smul_eq_mor (gwIsoBun_obj_q hsurj _).symm (gwIsoBun_obj_q hsurj _).symm

/-- **The group element of a morphism**: `φ = Ψ(g, q)` with `Ψ(q) = s(φ)`. -/
def gwIsoBun_g (φ : C.Mor) : Ψ.G := (gwIsoBun_exists_g hsurj φ).choose

theorem gwIsoBun_g_smul (φ : C.Mor) :
    gwIsoBun_g hsurj φ • gwIsoBun_q hsurj (C.toGroupoidStr.src φ) =
      gwIsoBun_q hsurj (C.toGroupoidStr.tgt φ) :=
  (gwIsoBun_exists_g hsurj φ).choose_spec.1

theorem gwIsoBun_mor_g (φ : C.Mor) :
    Ψ.mor (gwIsoBun_g hsurj φ, gwIsoBun_q hsurj (C.toGroupoidStr.src φ)) = φ :=
  (gwIsoBun_exists_g hsurj φ).choose_spec.2

/-- `g(Ψ(g, q)) = g`. -/
theorem gwIsoBun_g_mor (p : Ψ.G × Ψ.O) : gwIsoBun_g hsurj (Ψ.mor p) = p.1 := by
  have h1 := gwIsoBun_mor_g hsurj (Ψ.mor p)
  rw [gwIsoBun_q_eq hsurj (Ψ.src_mor p).symm] at h1
  exact congrArg Prod.fst (Ψ.mor_injective h1)

/-- `g(1_α) = 1`. -/
theorem gwIsoBun_g_unit (α : C.Obj) : gwIsoBun_g hsurj (C.toGroupoidStr.unit α) = 1 := by
  have h : Ψ.mor (1, gwIsoBun_q hsurj α) = C.toGroupoidStr.unit α :=
    (Ψ.functor.mor_unit _).trans (congrArg _ (gwIsoBun_obj_q hsurj α))
  rw [← h, gwIsoBun_g_mor]

/-- `g(φ ∘ ψ) = g(φ) g(ψ)`. -/
theorem gwIsoBun_g_comp (φ ψ : C.Mor) (h : C.toGroupoidStr.src φ = C.toGroupoidStr.tgt ψ) :
    gwIsoBun_g hsurj (C.toGroupoidStr.comp φ ψ) = gwIsoBun_g hsurj φ * gwIsoBun_g hsurj ψ := by
  set p := gwIsoBun_q hsurj (C.toGroupoidStr.src ψ)
  have hq : gwIsoBun_q hsurj (C.toGroupoidStr.src φ) = gwIsoBun_g hsurj ψ • p :=
    (congrArg (gwIsoBun_q hsurj) h).trans (gwIsoBun_g_smul hsurj ψ).symm
  have hφ : Ψ.mor (gwIsoBun_g hsurj φ, gwIsoBun_g hsurj ψ • p) = φ := by
    rw [← hq]; exact gwIsoBun_mor_g hsurj φ
  have hc : C.toGroupoidStr.comp φ ψ = Ψ.mor (gwIsoBun_g hsurj φ * gwIsoBun_g hsurj ψ, p) :=
    (congrArg₂ C.toGroupoidStr.comp hφ (gwIsoBun_mor_g hsurj ψ)).symm.trans
      (Ψ.functor.mor_comp (gwIsoBun_g hsurj φ, gwIsoBun_g hsurj ψ • p)
        (gwIsoBun_g hsurj ψ, p) rfl).symm
  rw [hc, gwIsoBun_g_mor]

end Single

/-! ## 3. The Banach functor `μ(Ψ(q)) = L(q)` and the vector bundle GCT -/

section Mu

variable {C : GCT.{u}} {Ψ : C.LocalUniformizer} (hsurj : ∀ α : C.Obj, ∃ q, Ψ.obj q = α)
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (ρ : GwIsoBunRep Ψ.toUniformizer F)

theorem gwIsoBun_sigma_ext {e e' : Σ α : C.Obj, ρ.L (gwIsoBun_q hsurj α)} (h1 : e.1 = e'.1)
    (h2 : (e.2 : F) = e'.2) : e = e' := by
  obtain ⟨a, v⟩ := e
  obtain ⟨b, w⟩ := e'
  change a = b at h1
  subst h1
  exact congrArg (Sigma.mk a) (Subtype.ext h2)

/-- `μ(φ) = g(φ) : L(q(s φ)) → L(q(t φ))`. -/
def gwIsoBun_map (φ : C.Mor) :
    ρ.L (gwIsoBun_q hsurj (C.toGroupoidStr.src φ)) ≃L[ℝ]
      ρ.L (gwIsoBun_q hsurj (C.toGroupoidStr.tgt φ)) :=
  gwIsoBun_actE ρ (gwIsoBun_g hsurj φ) (gwIsoBun_g_smul hsurj φ)

theorem gwIsoBun_sigmaAct_fst (φ : C.Mor) (e : Σ α : C.Obj, ρ.L (gwIsoBun_q hsurj α))
    (h : e.1 = C.toGroupoidStr.src φ) :
    (sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt
      (fun φ => (gwIsoBun_map hsurj ρ φ : _ → _)) φ e h).1 = C.toGroupoidStr.tgt φ := rfl

theorem gwIsoBun_sigmaAct_snd (φ : C.Mor) (e : Σ α : C.Obj, ρ.L (gwIsoBun_q hsurj α))
    (h : e.1 = C.toGroupoidStr.src φ) :
    ((sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt
      (fun φ => (gwIsoBun_map hsurj ρ φ : _ → _)) φ e h).2 : F) =
      ρ.act (gwIsoBun_g hsurj φ) e.2 := by
  obtain ⟨a, v⟩ := e
  change a = _ at h
  subst h
  rfl

/-- **The Banach functor `μ`** (2021 p. 824): `μ(Ψ(q)) = L(q)`, `μ(Ψ(g, q)) = g`. -/
def gwIsoBun_mu : BanachFunctor C.toGroupoidalCategory where
  V α := ρ.L (gwIsoBun_q hsurj α)
  complete _ := (ρ.isClosed_L _).completeSpace_coe
  map φ := gwIsoBun_map hsurj ρ φ
  act_unit e h := gwIsoBun_sigma_ext hsurj ρ (C.toGroupoidStr.tgt_unit _)
    ((gwIsoBun_sigmaAct_snd hsurj ρ _ e h).trans (by rw [gwIsoBun_g_unit, ρ.act_one]))
  act_comp φ ψ hφψ e h := gwIsoBun_sigma_ext hsurj ρ (C.toGroupoidStr.tgt_comp φ ψ hφψ) (by
    refine (gwIsoBun_sigmaAct_snd hsurj ρ _ e _).trans ?_
    refine Eq.trans ?_ (gwIsoBun_sigmaAct_snd hsurj ρ φ _ _).symm
    rw [gwIsoBun_sigmaAct_snd hsurj ρ ψ e h, gwIsoBun_g_comp hsurj φ ψ hφψ, ρ.act_mul])

/-- The vector `ξ ∈ F` of an object `(α, ξ)` of `E_μ`. -/
def gwIsoBun_ev (e : (gwIsoBun_mu hsurj ρ).EObj) : F :=
  ((show ρ.L (gwIsoBun_q hsurj e.1) from e.2) : F)

theorem gwIsoBun_mu_act_fst (φ : C.Mor) (e : (gwIsoBun_mu hsurj ρ).EObj)
    (h : (gwIsoBun_mu hsurj ρ).base e = C.toGroupoidStr.src φ) :
    ((gwIsoBun_mu hsurj ρ).act φ e h).1 = C.toGroupoidStr.tgt φ := rfl

theorem gwIsoBun_mu_act_snd (φ : C.Mor) (e : (gwIsoBun_mu hsurj ρ).EObj)
    (h : (gwIsoBun_mu hsurj ρ).base e = C.toGroupoidStr.src φ) :
    gwIsoBun_ev hsurj ρ ((gwIsoBun_mu hsurj ρ).act φ e h) =
      ρ.act (gwIsoBun_g hsurj φ) (gwIsoBun_ev hsurj ρ e) :=
  gwIsoBun_sigmaAct_snd hsurj ρ φ e h

theorem gwIsoBun_mu_ext {e e' : (gwIsoBun_mu hsurj ρ).EObj} (h1 : e.1 = e'.1)
    (h2 : gwIsoBun_ev hsurj ρ e = gwIsoBun_ev hsurj ρ e') : e = e' :=
  gwIsoBun_sigma_ext hsurj ρ h1 h2

variable (D : GwIsoBunData Ψ.toUniformizer F)

local notation "MU" => gwIsoBun_mu hsurj D.rep

theorem gwIsoBun_mem_q (k : D.K) : D.ι k ∈ D.rep.L (gwIsoBun_q hsurj (Ψ.obj (D.p k))) :=
  @Eq.subst _ (fun q => D.ι k ∈ D.rep.L q) _ _ (gwIsoBun_q_eq hsurj rfl).symm (D.ι_mem k)

/-- `Ψ̄(k) = (Ψ(p k), ι(k))`. -/
def gwIsoBun_kObj (k : D.K) : (MU).EObj :=
  ⟨Ψ.obj (D.p k), ⟨D.ι k, gwIsoBun_mem_q hsurj D k⟩⟩

theorem gwIsoBun_kObj_smul (g : Ψ.G) (k : D.K) :
    (MU).act (Ψ.mor (g, D.p k)) (gwIsoBun_kObj hsurj D k)
      (Ψ.src_mor (g, D.p k)).symm = gwIsoBun_kObj hsurj D (g • k) :=
  gwIsoBun_mu_ext hsurj D.rep ((Ψ.tgt_mor (g, D.p k)).trans (congrArg Ψ.obj (D.p_smul g k).symm))
    ((gwIsoBun_mu_act_snd hsurj D.rep _ _ _).trans
      ((congrArg (fun g' => D.rep.act g' (D.ι k)) (gwIsoBun_g_mor hsurj (g, D.p k))).trans
        (D.ι_smul g k).symm))

/-- **The functor `Ψ̄ : G ⋉ K → E_μ`**, `k ↦ (Ψ(p k), ι(k))`, `(g, k) ↦ (Ψ(g, p k), Ψ̄(k))`. -/
def gwIsoBun_kFunctor : GroupoidFunctor (GroupoidStr.translation Ψ.G D.K) (MU).groupoid where
  obj := gwIsoBun_kObj hsurj D
  mor x := ⟨(Ψ.mor (x.1, D.p x.2), gwIsoBun_kObj hsurj D x.2), (Ψ.src_mor (x.1, D.p x.2)).symm⟩
  src_mor _ := rfl
  tgt_mor x := gwIsoBun_kObj_smul hsurj D x.1 x.2
  mor_comp x y h := by
    have hy : x.2 = y.1 • y.2 := h
    have hc : (MU).groupoid.src
        (⟨(Ψ.mor (x.1, D.p x.2), gwIsoBun_kObj hsurj D x.2), (Ψ.src_mor (x.1, D.p x.2)).symm⟩ :
          (MU).EMor) =
        (MU).groupoid.tgt
          (⟨(Ψ.mor (y.1, D.p y.2), gwIsoBun_kObj hsurj D y.2), (Ψ.src_mor (y.1, D.p y.2)).symm⟩ :
            (MU).EMor) := by
      change gwIsoBun_kObj hsurj D x.2 = (MU).act (Ψ.mor (y.1, D.p y.2))
        (gwIsoBun_kObj hsurj D y.2) (Ψ.src_mor (y.1, D.p y.2)).symm
      rw [gwIsoBun_kObj_smul, hy]
    obtain ⟨h1, h2⟩ := groupoid_comp_of hc
    refine EMor.ext ?_ ?_
    · rw [h1]
      have hb := Ψ.functor.mor_comp (x.1, D.p x.2) (y.1, D.p y.2)
        (by change D.p x.2 = y.1 • D.p y.2; rw [hy, D.p_smul])
      exact hb
    · rw [h2]; rfl
  mor_unit k := EMor.ext (Ψ.functor.mor_unit (D.p k)) rfl

theorem gwIsoBun_kObj_lift (e : (MU).EObj) :
    gwIsoBun_kObj hsurj D (D.lift (gwIsoBun_q hsurj e.1) e.2) = e :=
  gwIsoBun_mu_ext hsurj D.rep
    ((congrArg Ψ.obj (D.p_lift _ _)).trans (gwIsoBun_obj_q hsurj e.1))
    (D.ι_lift _ _)

theorem gwIsoBun_kFunctor_orbitMap_bijective :
    Bijective (gwIsoBun_kFunctor hsurj D).orbitMap := by
  refine ⟨fun z z' hz => ?_, fun z => ?_⟩
  · induction z using Quotient.inductionOn with | h k => ?_
    induction z' using Quotient.inductionOn with | h k' => ?_
    obtain ⟨a, ha, hb⟩ := (GroupoidStr.π_eq_π_iff _).1 hz
    have ha' : a.e = gwIsoBun_kObj hsurj D k := ha
    have hb' : (MU).act a.φ a.e a.2 = gwIsoBun_kObj hsurj D k' := hb
    set g := gwIsoBun_g hsurj a.φ
    have hs : C.toGroupoidStr.src a.φ = Ψ.obj (D.p k) :=
      a.2.symm.trans (congrArg Sigma.fst ha')
    have hq : gwIsoBun_q hsurj (C.toGroupoidStr.src a.φ) = D.p k := gwIsoBun_q_eq hsurj hs.symm
    have hφ : Ψ.mor (g, D.p k) = a.φ := by rw [← hq]; exact gwIsoBun_mor_g hsurj a.φ
    have e1 : Ψ.obj (g • D.p k) = Ψ.obj (D.p k') := by
      have := congrArg Sigma.fst hb'
      rw [gwIsoBun_mu_act_fst, ← hφ, Ψ.tgt_mor] at this
      exact this
    have e2 : D.rep.act g (D.ι k) = D.ι k' := by
      have := congrArg (gwIsoBun_ev hsurj D.rep) hb'
      rw [gwIsoBun_mu_act_snd, ha'] at this
      exact this
    refine (GroupoidStr.π_eq_π_iff _).2 ⟨(g, k), rfl, ?_⟩
    exact D.ext ((D.p_smul g k).trans (Ψ.injective_obj e1)) ((D.ι_smul g k).trans e2)
  · induction z using Quotient.inductionOn with | h e => ?_
    exact ⟨(GroupoidStr.translation Ψ.G D.K).π (D.lift (gwIsoBun_q hsurj e.1) e.2),
      congrArg (MU).groupoid.π (gwIsoBun_kObj_lift hsurj D e)⟩

/-- `|G ⋉ K| ≃ |E_μ|`. -/
def gwIsoBun_orbitEquiv :
    (GroupoidStr.translation Ψ.G D.K).OrbitSpace ≃ (MU).groupoid.OrbitSpace :=
  Equiv.ofBijective _ (gwIsoBun_kFunctor_orbitMap_bijective hsurj D)

/-- **The topology `T` on `|E_μ|`**: the one making `|G ⋉ K| ≃ |E_μ|` a homeomorphism. -/
@[reducible] def gwIsoBun_topE : TopologicalSpace (MU).groupoid.OrbitSpace :=
  TopologicalSpace.coinduced (gwIsoBun_kFunctor hsurj D).orbitMap inferInstance

/-- `|G ⋉ K| ≃ₜ |E_μ|`. -/
def gwIsoBun_orbitHomeomorph :
    @Homeomorph (GroupoidStr.translation Ψ.G D.K).OrbitSpace
      (MU).groupoid.OrbitSpace _ (gwIsoBun_topE hsurj D) :=
  letI := gwIsoBun_topE hsurj D
  { toEquiv := gwIsoBun_orbitEquiv hsurj D
    continuous_toFun := continuous_coinduced_rng
    continuous_invFun := (continuous_coinduced_dom
      (f := (gwIsoBun_kFunctor hsurj D).orbitMap)).2
      (continuous_id.congr fun x => ((gwIsoBun_orbitEquiv hsurj D).symm_apply_apply x).symm) }

theorem gwIsoBun_isScSmoothMap_smul (g : Ψ.G) :
    D.B.toMPolyfold0.IsScSmoothMap D.B.toMPolyfold0 fun k : D.K => g • k :=
  (D.isStrongBundleMap_smul g).isScSmoothMap

instance gwIsoBun_metrizable_orbitK :
    MetrizableSpace (GroupoidStr.translation Ψ.G D.K).OrbitSpace :=
  metrizableSpace_translation_orbitSpace (gwIsoBun_isScSmoothMap_smul D)

theorem gwIsoBun_metrizableE :
    @MetrizableSpace (MU).groupoid.OrbitSpace (gwIsoBun_topE hsurj D) :=
  let _ := gwIsoBun_topE hsurj D
  (gwIsoBun_orbitHomeomorph hsurj D).symm.isEmbedding.metrizableSpace

theorem gwIsoBun_continuous_fiber (α : C.Obj) :
    @Continuous _ _ _ (gwIsoBun_topE hsurj D)
      fun v : D.rep.L (gwIsoBun_q hsurj α) => (MU).groupoid.π ((MU).objMk α v) := by
  let _ := gwIsoBun_topE hsurj D
  refine ((gwIsoBun_orbitHomeomorph hsurj D).continuous.comp
    (continuous_quot_mk.comp (D.continuous_lift _))).congr fun v => ?_
  exact congrArg (MU).groupoid.π (gwIsoBun_kObj_lift hsurj D ((MU).objMk α v))

theorem gwIsoBun_continuous_orbitProj :
    @Continuous _ _ (gwIsoBun_topE hsurj D) _ (MU).proj.orbitMap := by
  refine continuous_coinduced_dom.2 (continuous_coinduced_dom.2 ?_)
  exact Ψ.continuous_π_obj.comp D.B.continuous

theorem gwIsoBun_isOpenMap_orbitProj :
    @IsOpenMap _ _ (gwIsoBun_topE hsurj D) _ (MU).proj.orbitMap := by
  let _ := gwIsoBun_topE hsurj D
  intro U hU
  have hU' : IsOpen (((gwIsoBun_kFunctor hsurj D).orbitMap ∘
      (GroupoidStr.translation Ψ.G D.K).π) ⁻¹' U) :=
    hU.preimage ((gwIsoBun_orbitHomeomorph hsurj D).continuous.comp continuous_quot_mk)
  have hsurj' : Surjective ((gwIsoBun_kFunctor hsurj D).orbitMap ∘
      (GroupoidStr.translation Ψ.G D.K).π) :=
    (gwIsoBun_kFunctor_orbitMap_bijective hsurj D).2.comp (GroupoidStr.surjective_π _)
  have he : (MU).proj.orbitMap '' U =
      ((fun q : Ψ.O => C.toGroupoidStr.π (Ψ.obj q)) ∘ D.p) ''
        (((gwIsoBun_kFunctor hsurj D).orbitMap ∘
          (GroupoidStr.translation Ψ.G D.K).π) ⁻¹' U) := by
    conv_lhs => rw [← image_preimage_eq U hsurj']
    rw [image_image]
    rfl
  rw [he]
  exact (Ψ.isOpenMap_π_obj.comp D.B.isOpenMap_proj) _ hU'

/-- **The vector bundle GCT `P : E → C`** (2021 Definition 17.7.1): `μ(Ψ(q)) = L(q)`, with the
topology of `|E_μ| ≅ |G ⋉ K|`. -/
def gwIsoBun_V : C.VectorBundle where
  toBanachFunctor := gwIsoBun_mu hsurj D.rep
  topE := gwIsoBun_topE hsurj D
  metrizableE := gwIsoBun_metrizableE hsurj D
  continuous_fiber := gwIsoBun_continuous_fiber hsurj D
  surjective_orbitProj z := by
    induction z using Quotient.inductionOn with | h α => ?_
    exact ⟨(gwIsoBun_mu hsurj D.rep).groupoid.π ((gwIsoBun_mu hsurj D.rep).objMk α 0), rfl⟩
  continuous_orbitProj := gwIsoBun_continuous_orbitProj hsurj D
  isOpenMap_orbitProj := gwIsoBun_isOpenMap_orbitProj hsurj D

end Mu

/-! ## 4. The strong bundle uniformizer `Ψ̄`, the construction `F̄` and Proposition 3.39 -/

section Unif

open StrongBundleUniformizerConstruction StrongBundleUniformizerData PolyfoldConstruction
open StrongBundle

variable {C : GCT.{u}} {Ψ : C.LocalUniformizer} (hsurj : ∀ α : C.Obj, ∃ q, Ψ.obj q = α)
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (D : GwIsoBunData Ψ.toUniformizer F)

/-- The topology of `|E_μ|`, as an instance. -/
instance gwIsoBun_topE_mu : TopologicalSpace (gwIsoBun_mu hsurj D.rep).groupoid.OrbitSpace :=
  gwIsoBun_topE hsurj D

/-- The fibre map `K_q ≃L L(q) = μ(Ψ(q))`, `(q, ξ) ↦ ξ`. -/
def gwIsoBun_fiber (q : Ψ.O) :
    D.p ⁻¹' {q} ≃L[ℝ] (gwIsoBun_V hsurj D).V (Ψ.obj q) :=
  (D.fiber q).trans (gwIsoBun_castE D.rep (gwIsoBun_q_eq hsurj rfl).symm)

/-- **The data of the strong bundle uniformizer `Ψ̄ : G ⋉ K → E`** (2021 Definition 17.7.2
(1), (2)) over `Ψ`: the strong bundle `p : K → O` of `D`, the action of `G` and the fibre maps
`(q, ξ) ↦ ξ`. -/
def gwIsoBun_unifData : (gwIsoBun_V hsurj D).StrongBundleUniformizerData where
  base := Ψ
  K := D.K
  p := D.p
  B := D.B
  p_smul := D.p_smul
  isStrongBundleMap_smul := D.isStrongBundleMap_smul
  fiber := gwIsoBun_fiber hsurj D
  obj_smul g k := gwIsoBun_kObj_smul hsurj D g k

theorem gwIsoBun_unifData_obj (k : D.K) :
    (gwIsoBun_unifData hsurj D).obj k = gwIsoBun_kObj hsurj D k := rfl

theorem gwIsoBun_unifData_orbitMap :
    (gwIsoBun_unifData hsurj D).functor.orbitMap = gwIsoBun_orbitHomeomorph hsurj D := by
  funext z
  induction z using Quotient.inductionOn with | h k => rfl

include hsurj in
/-- The footprint of `Ψ` is all of `|C|`. -/
theorem gwIsoBun_footprint : Ψ.footprint = univ :=
  eq_univ_of_forall fun z => Quotient.inductionOn z fun α => by
    obtain ⟨q, hq⟩ := hsurj α
    exact Ψ.mem_footprint_iff.2 ⟨q, by rw [hq]; rfl⟩

/-- **The strong bundle uniformizer `Ψ̄`** (2021 Definition 17.7.2): `|Ψ̄|` is a
homeomorphism onto `|E| = |P|⁻¹(|Ψ|(|O|))`. -/
def gwIsoBun_unif : (gwIsoBun_V hsurj D).StrongBundleUniformizer where
  toStrongBundleUniformizerData := gwIsoBun_unifData hsurj D
  isOpenEmbedding_orbitMap := by
    rw [gwIsoBun_unifData_orbitMap]
    exact (gwIsoBun_orbitHomeomorph hsurj D).isOpenEmbedding
  range_orbitMap := by
    rw [gwIsoBun_unifData_orbitMap]
    change range (gwIsoBun_orbitHomeomorph hsurj D) = _
    rw [Homeomorph.range_coe]
    change univ = (gwIsoBun_V hsurj D).proj.orbitMap ⁻¹' Ψ.footprint
    rw [gwIsoBun_footprint hsurj, preimage_univ]

theorem gwIsoBun_unif_base : (gwIsoBun_unif hsurj D).base = Ψ := rfl

variable (S : C.PolyfoldConstruction) (hmem : ∀ α, Ψ ∈ S.F α)

/-- **The strong bundle uniformizer construction `F̄(α) = {Ψ̄}`** (2021 Definition 17.7.3)
over a polyfold construction with `Ψ ∈ F(α)` for every `α`. -/
def gwIsoBun_Fb : (gwIsoBun_V hsurj D).StrongBundleUniformizerConstruction S where
  F _ := {gwIsoBun_unif hsurj D}
  base_mem α Ψb h := by
    rw [mem_singleton_iff.1 h]
    exact hmem α

/-- `Ψ̄` as a member of `F̄`. -/
abbrev gwIsoBun_Ψb (α : C.Obj) : (gwIsoBun_Fb hsurj D S hmem).Unif :=
  ⟨gwIsoBun_unif hsurj D, α, rfl⟩

theorem gwIsoBun_unif_eq (Ψb : (gwIsoBun_Fb hsurj D S hmem).Unif) (α : C.Obj) :
    Ψb = gwIsoBun_Ψb hsurj D S hmem α := by
  obtain ⟨Ψb, β, h⟩ := Ψb
  exact Subtype.ext h

/-- **Every object carries a strong bundle uniformizer of `F̄`**. -/
theorem gwIsoBun_hasBundleUniformizers : HasBundleUniformizers (gwIsoBun_Fb hsurj D S hmem) :=
  fun _ => ⟨_, mem_singleton _⟩

theorem gwIsoBun_hasBundleUniformizersOnClasses :
    HasBundleUniformizersOnClasses (gwIsoBun_Fb hsurj D S hmem) :=
  (gwIsoBun_hasBundleUniformizers hsurj D S hmem).onClasses

/-- The underlying uniformizer `Ψ` of `Ψ̄`, as a member of `F`. -/
abbrev gwIsoBun_PU (α : C.Obj) : S.Unif :=
  (gwIsoBun_Fb hsurj D S hmem).baseUnif (gwIsoBun_Ψb hsurj D S hmem α)

variable {hsurj D S hmem} (α : C.Obj)

instance gwIsoBun_paracompact_transSpace :
    ParacompactSpace (pullbackSpace (gwIsoBun_Ψb hsurj D S hmem α).1.p
      fun a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α) => a.src) :=
  (gwIsoBun_Ψb hsurj D S hmem α).1.B.paracompactSpace_pullback
    (S.transPolyfold (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α)) _

/-- On `M(Ψ, Ψ)`: `a = Ψ̂(g, s(a))` with `(g, ·) = Ψ̂⁻¹(a)`. -/
theorem gwIsoBun_mor_eq (a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α)) :
    a.mor = Ψ.mor ((S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1, a.src) := by
  have h := S.hat_hatInv (gwIsoBun_PU hsurj D S hmem α) a
  have h1 : a.mor = Ψ.mor (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a) :=
    (congrArg (·.mor) h).symm
  have h2 : a.src = (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).2 := (congrArg (·.src) h).symm
  rw [h1, h2]
  rfl

theorem gwIsoBun_tgt_eq (a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α)) :
    (show Ψ.O from a.tgt) = (show Ψ.G from (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1) •
      (show Ψ.O from a.src) := by
  have h := S.hat_hatInv (gwIsoBun_PU hsurj D S hmem α) a
  have h1 : a.tgt = (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1 •
      (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).2 := (congrArg (·.tgt) h).symm
  have h2 : a.src = (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).2 := (congrArg (·.src) h).symm
  exact h1.trans (congrArg _ h2.symm)

theorem gwIsoBun_hatInv_fst {g : Ψ.G}
    {a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α)}
    (ha : a ∈ S.hatSheet (gwIsoBun_PU hsurj D S hmem α) g) :
    (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1 = g := by
  obtain ⟨p, hp, rfl⟩ := ha
  rw [S.hatInv_hat]
  exact hp.1

theorem gwIsoBun_mem_hatSheet
    (a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α)) :
    a ∈ S.hatSheet (gwIsoBun_PU hsurj D S hmem α)
      (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1 :=
  ⟨S.hatInv (gwIsoBun_PU hsurj D S hmem α) a, ⟨rfl, mem_univ _⟩,
    S.hat_hatInv (gwIsoBun_PU hsurj D S hmem α) a⟩

/-- **`t̄(a, k) = g ∗ k`** for `a = Ψ̂(g, p k)`. -/
theorem gwIsoBun_transT_eq (x : (gwIsoBun_Fb hsurj D S hmem).TransSpace
    (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α)) :
    (show D.K from (gwIsoBun_Fb hsurj D S hmem).transT
      (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α) x) =
      (show Ψ.G from (S.hatInv (gwIsoBun_PU hsurj D S hmem α) x.1.1).1) •
        (show D.K from x.1.2) := by
  apply (gwIsoBun_unifData hsurj D).obj_injective
  refine (obj_transAct (Ψ := gwIsoBun_unifData hsurj D) (Ψ' := gwIsoBun_unifData hsurj D)
    x.1.1 x.1.2 x.2).trans ?_
  refine Eq.trans ?_ (gwIsoBun_kObj_smul hsurj D _ x.1.2)
  refine act_congr ?_ rfl _ _
  refine (gwIsoBun_mor_eq α x.1.1).trans ?_
  have hk : D.p x.1.2 = x.1.1.src := x.2
  rw [hk]

theorem gwIsoBun_transT_eqOn_sheet (g : Ψ.G) :
    EqOn ((gwIsoBun_Fb hsurj D S hmem).transT
        (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α))
      ((fun k : D.K => g • k) ∘ pullbackProj' (gwIsoBun_Ψb hsurj D S hmem α).1.p
        fun a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α) => a.src)
      (pullbackProj (gwIsoBun_Ψb hsurj D S hmem α).1.p
        (fun a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α) => a.src) ⁻¹'
          S.hatSheet (gwIsoBun_PU hsurj D S hmem α) g) := by
  intro x hx
  refine (gwIsoBun_transT_eq α x).trans ?_
  exact congrArg (fun g' : Ψ.G => g' • (show D.K from x.1.2))
    (gwIsoBun_hatInv_fst α hx)

/-- `g ∗ pr₂ : s*K → K`, a strong bundle map covering `g ∗ s`. -/
theorem gwIsoBun_isStrongBundleMap_smul_pullbackProj' (g : Ψ.G) :
    ((gwIsoBun_Fb hsurj D S hmem).transBundle
        (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α)).IsStrongBundleMap
        (gwIsoBun_Ψb hsurj D S hmem α).1.B
      ((fun q : Ψ.O => g • q) ∘
        fun a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α) => a.src)
      ((fun k : D.K => g • k) ∘ pullbackProj' (gwIsoBun_Ψb hsurj D S hmem α).1.p
        fun a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α) => a.src) :=
  (D.isStrongBundleMap_smul g).comp
    ((gwIsoBun_Ψb hsurj D S hmem α).1.B.isStrongBundleMap_pullbackProj'
      ((gwIsoBun_Fb hsurj D S hmem).isScSmoothMap_trSrc
        (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α)))

variable (hc : Continuous (S.hat (gwIsoBun_PU hsurj D S hmem α)))

include hc in
theorem gwIsoBun_isOpen_sheet (g : Ψ.G) :
    IsOpen (S.hatSheet (gwIsoBun_PU hsurj D S hmem α) g) :=
  (S.lemma_17_1_9_of_continuous _ hc).2.1 g

include hc in
/-- **`t̄ : M(Ψ̄, Ψ̄) → K` is a strong bundle map covering `t`** (Proposition 3.39 (1)). -/
theorem gwIsoBun_isStrongBundleMap_transT :
    ((gwIsoBun_Fb hsurj D S hmem).transBundle
        (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α)).IsStrongBundleMap
      (gwIsoBun_Ψb hsurj D S hmem α).1.B (fun a => a.tgt)
      ((gwIsoBun_Fb hsurj D S hmem).transT
        (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α)) :=
  isStrongBundleMap_of_locally_eqOn (fun x => p_transAct x.1.1 x.1.2 x.2) fun a =>
    ⟨S.hatSheet (gwIsoBun_PU hsurj D S hmem α) (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1,
      gwIsoBun_isOpen_sheet α hc _, gwIsoBun_mem_hatSheet α a, _, _,
      gwIsoBun_isStrongBundleMap_smul_pullbackProj' α _, gwIsoBun_transT_eqOn_sheet α _⟩

omit [CompleteSpace F] in
/-- `g ∗ · : K → K` is a strong bundle isomorphism over `O`. -/
theorem gwIsoBun_isStrongBundleIsoOn_smul (D : GwIsoBunData Ψ.toUniformizer F) (g : Ψ.G) :
    D.B.IsStrongBundleIsoOn D.B (D.isStrongBundleMap_smul g) univ univ :=
  isStrongBundleIsoOn_univ_of_inverse (D.isStrongBundleMap_smul g)
    (D.isStrongBundleMap_smul g⁻¹) (Ψ.smooth_smul g) (Ψ.smooth_smul g⁻¹)
    (fun x => inv_smul_smul g x) (fun x => smul_inv_smul g x) (fun y => inv_smul_smul g y)
    (fun y => smul_inv_smul g y)

theorem gwIsoBun_isScDiffeoOn_smul (Ψ : C.LocalUniformizer) (g : Ψ.G) :
    Ψ.P.IsScDiffeoOn Ψ.P (fun x => g • x) (fun x => g⁻¹ • x) univ univ :=
  ⟨Ψ.smooth_smul g, Ψ.smooth_smul g⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
    fun x _ => inv_smul_smul g x, fun x _ => smul_inv_smul g x⟩

include hc in
/-- **`t̄` is a local strong bundle isomorphism** (Proposition 3.39 (1)): over `W ∩ U(g)`,
where `s` is an sc-diffeomorphism, `t̄ = (g ∗ ·) ∘ s̄`. -/
theorem gwIsoBun_isLocalStrongBundleIso_transT
    (a : S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α)) :
    ∃ (W : Set (S.Tr (gwIsoBun_PU hsurj D S hmem α) (gwIsoBun_PU hsurj D S hmem α)))
      (W' : Set Ψ.O), a ∈ W ∧
      ((gwIsoBun_Fb hsurj D S hmem).transBundle
        (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α)).IsStrongBundleIsoOn
        (gwIsoBun_Ψb hsurj D S hmem α).1.B (gwIsoBun_isStrongBundleMap_transT α hc) W W' := by
  obtain ⟨W, W', σ, ha, hd⟩ := S.isLocalScDiffeo_trSrc _ _ a
  have hW₀ : IsOpen (W ∩ S.hatSheet (gwIsoBun_PU hsurj D S hmem α)
      (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1) :=
    hd.isOpen_source.inter (gwIsoBun_isOpen_sheet α hc _)
  have hd₀ := hd.restrict hW₀ inter_subset_left
  have hi₁ := (gwIsoBun_Ψb hsurj D S hmem α).1.B.isStrongBundleIsoOn_pullbackProj'
    ((gwIsoBun_Fb hsurj D S hmem).isScSmoothMap_trSrc
      (gwIsoBun_Ψb hsurj D S hmem α) (gwIsoBun_Ψb hsurj D S hmem α)) hd₀ a
  have hi₂ := (gwIsoBun_isStrongBundleIsoOn_smul D
    (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1).restrict
    (gwIsoBun_isScDiffeoOn_smul Ψ _) hd₀.isOpen_target (subset_univ _)
  refine ⟨W ∩ S.hatSheet (gwIsoBun_PU hsurj D S hmem α)
      (S.hatInv (gwIsoBun_PU hsurj D S hmem α) a).1, _, ⟨ha, gwIsoBun_mem_hatSheet α a⟩,
    isStrongBundleIsoOn_of_eqOn (hi₂.comp hi₁) ?_ ?_⟩
  · intro a' ha'
    refine Eq.trans ?_ (gwIsoBun_tgt_eq α a').symm
    rw [gwIsoBun_hatInv_fst α ha'.2]
    rfl
  · exact fun x hx => (gwIsoBun_transT_eqOn_sheet α _ hx.2).symm

variable {α}

/-- **Proposition 3.39 (1) for `F̄ = {Ψ̄}`**: on the transition sets `M(Ψ̄, Ψ̄)` (the only
ones), `t̄` is a strong bundle map covering `t` and a local strong bundle isomorphism. -/
theorem gwIsoBun_proposition_3_39
    (hc : ∀ Ψu : S.Unif, Ψu.1 = Ψ → Continuous (S.hat Ψu)) :
    Proposition_3_39 (gwIsoBun_Fb hsurj D S hmem) := by
  have key : ∀ Ψb Ψb' : (gwIsoBun_Fb hsurj D S hmem).Unif, ∃ β,
      Ψb = gwIsoBun_Ψb hsurj D S hmem β ∧ Ψb' = gwIsoBun_Ψb hsurj D S hmem β :=
    fun Ψb Ψb' => Ψb.2.elim fun β _ =>
      ⟨β, gwIsoBun_unif_eq hsurj D S hmem Ψb β, gwIsoBun_unif_eq hsurj D S hmem Ψb' β⟩
  refine ⟨fun Ψb Ψb' => ?_, fun Ψb Ψb' a => ?_⟩
  · obtain ⟨β, rfl, rfl⟩ := key Ψb Ψb'
    exact gwIsoBun_isStrongBundleMap_transT β (hc _ rfl)
  · obtain ⟨β, rfl, rfl⟩ := key Ψb Ψb'
    exact gwIsoBun_isLocalStrongBundleIso_transT β (hc _ rfl) a

end Unif

end GWMemoir
