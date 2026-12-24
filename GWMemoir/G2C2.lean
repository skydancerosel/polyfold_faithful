import GWMemoir.G2C1

/-!
# The strong bundle over a GCT covered by uniformizers with finite groups: the total space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the lifted
families and Proposition 3.39), read through the 2021 book, Definitions 17.7.1–17.7.4.

`C` is a GCT, `Ψ_i : G_i ⋉ O_i → C` are local uniformizers such that every object is isomorphic to
some `Ψ_i(q)`, over `O_i` there is bundle data `D_i`, and `T` is a cocycle indexed by the
transitions (`G2cCocycle`).

* `G2cCocycle.M φ hs ht : L_i(q) → L_j(q')`: the map of the transition `(q, φ, q')`, for a morphism
  `φ : Ψ_i(q) → Ψ_j(q')`; `M_comp`, `M_unit`, `M_smul`.
* `g2cMu`: the Banach functor.  Every object `α` has a chosen isomorphism `ψ_α : α → Ψ_i(q)`;
  `μ(α) = L_i(q)` and `μ(φ)` is the map of `ψ_β ∘ φ ∘ ψ_α⁻¹`, `φ : α → β`.
* `g2cObj i : K_i → E`, `k ↦ (Ψ_i(p k), M_{ψ}(ι k))`; `g2c_act_eq`: a morphism `χ : α → Ψ_j(q)`
  maps `(α, v)` to `g2cObj j` of the point over `q` with the vector `g2cVal`.
* **`g2c_π_eq_iff`**: `|k| = |k'|` in `|E|` iff `ι(k') = T_a(ι(k))` for a transition `a` from `p(k)`
  to `p(k')`; `g2c_π_eq_iff_self`: for one chart, iff `k' = g k` for some `g ∈ G_i`.
* `g2cTopE`: the finest topology of `|E|` for which every `K_i → |E|` is continuous.
* `g2cTau i j`: the map `(a, k) ↦ T_a(k)` from the pull-back `s*K_i` over the transition M-polyfold
  `M(Ψ_i, Ψ_j)` to `K_j`; `G2cTrans`: every `g2cTau i j` is a strong bundle map covering `t` and a
  local strong bundle isomorphism.
* `G2cLocalData`: near every `a ∈ M(Ψ_i, Ψ_j)` the transitions `b` are given by their source,
  `t(b) = θ(s b)`, and `T_b` by a local strong bundle isomorphism over `θ`;
  **`g2c_trans_of_local`**: this gives `G2cTrans`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle

open GroupoidStr (TransitionSet)

/-! ## 1. The map of a morphism between chart objects -/

section M

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {D : ∀ i, GwIsoBunData (Φ i) (F i)} (T : G2cCocycle D)

namespace G2cCocycle

/-- **The map of a morphism** `φ : Φ_i(q) → Φ_j(q')`. -/
def M (φ : C.Mor) {i j : κ} {q : (Φ i).O} {q' : (Φ j).O} (hs : C.toGroupoidStr.src φ = (Φ i).obj q)
    (ht : C.toGroupoidStr.tgt φ = (Φ j).obj q') : (D i).rep.L q →L[ℝ] (D j).rep.L q' :=
  T.T i j ⟨q, φ, q', hs, ht⟩

theorem M_eq {i j : κ} (a : (Φ i).Trans (Φ j)) : T.M a.mor a.src_mor a.tgt_mor = T.T i j a := rfl

theorem M_congr {φ φ' : C.Mor} (h : φ = φ') {i j : κ} {q : (Φ i).O} {q' : (Φ j).O}
    (hs : C.toGroupoidStr.src φ = (Φ i).obj q) (ht : C.toGroupoidStr.tgt φ = (Φ j).obj q')
    (v : (D i).rep.L q) : T.M φ hs ht v = T.M φ' (h ▸ hs) (h ▸ ht) v := by
  subst h; rfl

theorem M_comp {φ φ' : C.Mor} {i j k : κ} {q : (Φ i).O} {q' : (Φ j).O} {q'' : (Φ k).O}
    (hs : C.toGroupoidStr.src φ = (Φ i).obj q) (ht : C.toGroupoidStr.tgt φ = (Φ j).obj q')
    (hs' : C.toGroupoidStr.src φ' = (Φ j).obj q') (ht' : C.toGroupoidStr.tgt φ' = (Φ k).obj q'')
    (v : (D i).rep.L q) :
    T.M φ' hs' ht' (T.M φ hs ht v) = T.M (C.toGroupoidStr.comp φ' φ)
      ((C.toGroupoidStr.src_comp _ _ (hs'.trans ht.symm)).trans hs)
      ((C.toGroupoidStr.tgt_comp _ _ (hs'.trans ht.symm)).trans ht') v :=
  Subtype.ext (T.T_comp i j k ⟨q', φ', q'', hs', ht'⟩ ⟨q, φ, q', hs, ht⟩ rfl v _ rfl).symm

theorem M_unit {φ : C.Mor} {i : κ} {q : (Φ i).O} (h : φ = C.toGroupoidStr.unit ((Φ i).obj q))
    (hs : C.toGroupoidStr.src φ = (Φ i).obj q) (ht : C.toGroupoidStr.tgt φ = (Φ i).obj q)
    (v : (D i).rep.L q) : T.M φ hs ht v = v := by
  subst h
  exact Subtype.ext (T.T_unit i q v)

/-- The map of a unit between equal points. -/
theorem M_unit_val {φ : C.Mor} {i : κ} {q q' : (Φ i).O} (h : φ = C.toGroupoidStr.unit ((Φ i).obj q))
    (hs : C.toGroupoidStr.src φ = (Φ i).obj q) (ht : C.toGroupoidStr.tgt φ = (Φ i).obj q')
    (v : (D i).rep.L q) : (T.M φ hs ht v : F i) = v := by
  have e : q = q' := (Φ i).injective_obj
    (((congrArg C.toGroupoidStr.tgt h).trans (C.toGroupoidStr.tgt_unit _)).symm.trans ht)
  subst e
  rw [T.M_unit h]

/-- The map of `Φ_i(g, q)` is the action of `g`. -/
theorem M_smul {i : κ} (g : (Φ i).G) {q q' : (Φ i).O} {φ : C.Mor} (h : φ = (Φ i).mor (g, q))
    (hs : C.toGroupoidStr.src φ = (Φ i).obj q) (ht : C.toGroupoidStr.tgt φ = (Φ i).obj q')
    (v : (D i).rep.L q) : (T.M φ hs ht v : F i) = (D i).rep.act g v := by
  have e : g • q = q' := (Φ i).injective_obj
    (((Φ i).tgt_mor (g, q)).symm.trans ((congrArg C.toGroupoidStr.tgt h).symm.trans ht))
  subst e
  subst h
  exact T.T_hat i g q v

end G2cCocycle

end M

/-! ## 2. The Banach functor -/

section Mu

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)

/-- The chart of an object. -/
def g2cH (α : C.Obj) : κ := (hcov α).choose

/-- The point of the chart of an object. -/
def g2cQ (α : C.Obj) : (Ψ (g2cH hcov α)).O := (hcov α).choose_spec.choose

/-- The isomorphism `ψ_α : α → Ψ_i(q)`. -/
def g2cPsi (α : C.Obj) : C.Mor := (hcov α).choose_spec.choose_spec.choose

theorem g2cPsi_src (α : C.Obj) : C.toGroupoidStr.src (g2cPsi hcov α) = α :=
  (hcov α).choose_spec.choose_spec.choose_spec.1

theorem g2cPsi_tgt (α : C.Obj) :
    C.toGroupoidStr.tgt (g2cPsi hcov α) = (Ψ (g2cH hcov α)).obj (g2cQ hcov α) :=
  (hcov α).choose_spec.choose_spec.choose_spec.2

/-- The fibre `μ(α) = L_i(q)`. -/
abbrev g2cFibre (α : C.Obj) : Type 1 := (D (g2cH hcov α)).rep.L (g2cQ hcov α)

/-- **The vector of `v ∈ μ(α)` in the chart `j` at `q`** along `χ : α → Ψ_j(q)`: the map of
`χ ∘ ψ_α⁻¹`. -/
def g2cIn {α : C.Obj} {j : κ} {q : (Ψ j).O} (χ : C.Mor) (hs : C.toGroupoidStr.src χ = α)
    (ht : C.toGroupoidStr.tgt χ = (Ψ j).obj q) : g2cFibre hcov (D := D) α →L[ℝ] (D j).rep.L q :=
  T.M (C.toGroupoidStr.comp χ (C.toGroupoidStr.inv (g2cPsi hcov α)))
    ((C.toGroupoidStr.src_comp _ _ (by rw [C.toGroupoidStr.tgt_inv, g2cPsi_src, hs])).trans
      ((C.toGroupoidStr.src_inv _).trans (g2cPsi_tgt hcov α)))
    ((C.toGroupoidStr.tgt_comp _ _ (by rw [C.toGroupoidStr.tgt_inv, g2cPsi_src, hs])).trans ht)

/-- The composite of `g2cIn χ` with the map of `φ : Ψ_j(q) → Ψ_k(q')`. -/
theorem g2c_M_in {α : C.Obj} {j k : κ} {q : (Ψ j).O} {q' : (Ψ k).O} {χ φ : C.Mor}
    (hs : C.toGroupoidStr.src χ = α) (ht : C.toGroupoidStr.tgt χ = (Ψ j).obj q)
    (hs' : C.toGroupoidStr.src φ = (Ψ j).obj q) (ht' : C.toGroupoidStr.tgt φ = (Ψ k).obj q')
    (v : g2cFibre hcov (D := D) α) :
    T.M φ hs' ht' (g2cIn hcov T χ hs ht v) = g2cIn hcov T (C.toGroupoidStr.comp φ χ)
      ((C.toGroupoidStr.src_comp _ _ (hs'.trans ht.symm)).trans hs)
      ((C.toGroupoidStr.tgt_comp _ _ (hs'.trans ht.symm)).trans ht') v := by
  refine (T.M_comp _ _ _ _ _).trans (T.M_congr ?_ _ _ _)
  exact (C.toGroupoidStr.comp_assoc _ _ _ (hs'.trans ht.symm)
    (by rw [C.toGroupoidStr.tgt_inv, g2cPsi_src, hs])).symm

theorem g2cIn_congr {α : C.Obj} {j : κ} {q : (Ψ j).O} {χ χ' : C.Mor} (h : χ = χ')
    (hs : C.toGroupoidStr.src χ = α) (ht : C.toGroupoidStr.tgt χ = (Ψ j).obj q)
    (v : g2cFibre hcov (D := D) α) :
    g2cIn hcov T χ hs ht v = g2cIn hcov T χ' (h ▸ hs) (h ▸ ht) v := by
  subst h; rfl

/-- `g2cIn` along `ψ_α` itself is the identity. -/
theorem g2cIn_psi (α : C.Obj) (v : g2cFibre hcov (D := D) α) :
    g2cIn hcov T (g2cPsi hcov α) (g2cPsi_src hcov α) (g2cPsi_tgt hcov α) v = v :=
  T.M_unit ((C.toGroupoidStr.comp_inv _).trans (congrArg _ (g2cPsi_tgt hcov α))) _ _ v

/-- `μ(φ)` for `φ : α → β`: the map of `ψ_β ∘ φ ∘ ψ_α⁻¹`. -/
def g2cTH (φ : C.Mor) {α β : C.Obj} (hs : C.toGroupoidStr.src φ = α)
    (ht : C.toGroupoidStr.tgt φ = β) : g2cFibre hcov (D := D) α →L[ℝ] g2cFibre hcov (D := D) β :=
  g2cIn hcov T (C.toGroupoidStr.comp (g2cPsi hcov β) φ)
    ((C.toGroupoidStr.src_comp _ _ ((g2cPsi_src hcov β).trans ht.symm)).trans hs)
    ((C.toGroupoidStr.tgt_comp _ _ ((g2cPsi_src hcov β).trans ht.symm)).trans (g2cPsi_tgt hcov β))

/-- `g2cIn χ ∘ μ(φ) = g2cIn (χ ∘ φ)`. -/
theorem g2cIn_TH {φ χ : C.Mor} {α β : C.Obj} (hs : C.toGroupoidStr.src φ = α)
    (ht : C.toGroupoidStr.tgt φ = β) {j : κ} {q : (Ψ j).O} (hs' : C.toGroupoidStr.src χ = β)
    (ht' : C.toGroupoidStr.tgt χ = (Ψ j).obj q) (v : g2cFibre hcov (D := D) α) :
    g2cIn hcov T χ hs' ht' (g2cTH hcov T φ hs ht v) = g2cIn hcov T (C.toGroupoidStr.comp χ φ)
      ((C.toGroupoidStr.src_comp _ _ (hs'.trans ht.symm)).trans hs)
      ((C.toGroupoidStr.tgt_comp _ _ (hs'.trans ht.symm)).trans ht') v := by
  have e1 : C.toGroupoidStr.src χ = C.toGroupoidStr.tgt (C.toGroupoidStr.inv (g2cPsi hcov β)) := by
    rw [C.toGroupoidStr.tgt_inv, g2cPsi_src, hs']
  have e2 : C.toGroupoidStr.src (g2cPsi hcov β) = C.toGroupoidStr.tgt φ :=
    (g2cPsi_src hcov β).trans ht.symm
  refine (g2c_M_in hcov T _ _ _ _ v).trans (g2cIn_congr hcov T ?_ _ _ v)
  rw [C.toGroupoidStr.comp_assoc _ _ _ e1
    (by rw [C.toGroupoidStr.src_inv, C.toGroupoidStr.tgt_comp _ _ e2]),
    GroupoidStr.inv_comp_cancel_left e2]

theorem g2cTH_comp {φ φ' : C.Mor} {α β γ : C.Obj} (hs : C.toGroupoidStr.src φ = α)
    (ht : C.toGroupoidStr.tgt φ = β) (hs' : C.toGroupoidStr.src φ' = β)
    (ht' : C.toGroupoidStr.tgt φ' = γ) (v : g2cFibre hcov (D := D) α) :
    g2cTH hcov T φ' hs' ht' (g2cTH hcov T φ hs ht v) = g2cTH hcov T (C.toGroupoidStr.comp φ' φ)
      ((C.toGroupoidStr.src_comp _ _ (hs'.trans ht.symm)).trans hs)
      ((C.toGroupoidStr.tgt_comp _ _ (hs'.trans ht.symm)).trans ht') v :=
  (g2cIn_TH hcov T hs ht _ _ v).trans (g2cIn_congr hcov T
    (C.toGroupoidStr.comp_assoc _ _ _ ((g2cPsi_src hcov γ).trans ht'.symm)
      (hs'.trans ht.symm)) _ _ v)

theorem g2cTH_congr {φ φ' : C.Mor} (h : φ = φ') {α β : C.Obj} (hs : C.toGroupoidStr.src φ = α)
    (ht : C.toGroupoidStr.tgt φ = β) (v : g2cFibre hcov (D := D) α) :
    g2cTH hcov T φ hs ht v = g2cTH hcov T φ' (h ▸ hs) (h ▸ ht) v := by
  subst h; rfl

theorem g2cTH_unit {φ : C.Mor} {α : C.Obj} (h : φ = C.toGroupoidStr.unit α)
    (hs : C.toGroupoidStr.src φ = α) (ht : C.toGroupoidStr.tgt φ = α)
    (v : g2cFibre hcov (D := D) α) : g2cTH hcov T φ hs ht v = v := by
  subst h
  exact (g2cIn_congr hcov T (GroupoidStr.comp_unit_of_eq (g2cPsi_src hcov α)) _ _ v).trans
    (g2cIn_psi hcov T α v)

/-- `μ(φ)`, a topological linear isomorphism. -/
def g2cMap (φ : C.Mor) : g2cFibre hcov (D := D) (C.toGroupoidStr.src φ) ≃L[ℝ]
    g2cFibre hcov (D := D) (C.toGroupoidStr.tgt φ) :=
  ContinuousLinearEquiv.equivOfInverse (g2cTH hcov T φ rfl rfl)
    (g2cTH hcov T (C.toGroupoidStr.inv φ) (C.toGroupoidStr.src_inv φ) (C.toGroupoidStr.tgt_inv φ))
    (fun v => (g2cTH_comp hcov T _ _ _ _ v).trans
      (g2cTH_unit hcov T (C.toGroupoidStr.inv_comp φ) _ _ v))
    (fun v => (g2cTH_comp hcov T _ _ _ _ v).trans
      (g2cTH_unit hcov T (C.toGroupoidStr.comp_inv φ) _ _ v))

theorem g2c_ext {a b : C.Obj} {φ : C.Mor} (h : φ = C.toGroupoidStr.unit a)
    (hs : C.toGroupoidStr.src φ = a) (ht : C.toGroupoidStr.tgt φ = b)
    {v : g2cFibre hcov (D := D) a} {w : g2cFibre hcov (D := D) b}
    (hv : g2cTH hcov T φ hs ht v = w) :
    (⟨a, v⟩ : Σ α, g2cFibre hcov (D := D) α) = ⟨b, w⟩ := by
  have e : a = b := by rw [← ht, h, C.toGroupoidStr.tgt_unit]
  subst e
  rw [g2cTH_unit hcov T h] at hv
  rw [hv]

theorem g2c_sigmaAct (φ : C.Mor) (e : Σ α, g2cFibre hcov (D := D) α)
    (h : e.1 = C.toGroupoidStr.src φ) :
    sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt (fun φ => (g2cMap hcov T φ : _ → _)) φ e h =
      ⟨C.toGroupoidStr.tgt φ, g2cTH hcov T φ h.symm rfl e.2⟩ := by
  obtain ⟨a, v⟩ := e
  change a = _ at h
  subst h; rfl

/-- **The Banach functor `μ`**: `μ(α) = L_i(q)` for the chosen `ψ_α : α → Ψ_i(q)`, and `μ(φ)` the
map of `ψ_β ∘ φ ∘ ψ_α⁻¹`. -/
def g2cMu : BanachFunctor C.toGroupoidalCategory where
  V α := g2cFibre hcov (D := D) α
  complete α := ((D (g2cH hcov α)).rep.isClosed_L _).completeSpace_coe
  map φ := g2cMap hcov T φ
  act_unit e h := by
    rw [g2c_sigmaAct]
    have hu := C.toGroupoidStr.tgt_unit e.1
    refine g2c_ext hcov T (φ := C.toGroupoidStr.unit e.1) (by rw [hu])
      ((C.toGroupoidStr.src_unit _).trans hu.symm) hu ?_
    refine (g2cTH_comp hcov T _ _ _ _ _).trans (g2cTH_unit hcov T ?_ _ _ _)
    exact GroupoidStr.unit_comp_of_eq hu
  act_comp φ φ' hφ e h := by
    obtain ⟨a, v⟩ := e
    change a = _ at h
    subst h
    have ht := C.toGroupoidStr.tgt_comp φ φ' hφ
    refine (g2c_sigmaAct hcov T _ _ _).trans
      ((g2c_ext hcov T (φ := C.toGroupoidStr.unit (C.toGroupoidStr.tgt φ)) (by rw [ht])
        ((C.toGroupoidStr.src_unit _).trans ht.symm) (C.toGroupoidStr.tgt_unit _) ?_).trans
      (g2c_sigmaAct hcov T φ _ _).symm)
    refine (g2cTH_comp hcov T _ _ _ _ _).trans ?_
    refine (g2cTH_congr hcov T (GroupoidStr.unit_comp_of_eq ht) _ _ _).trans ?_
    exact (g2cTH_comp hcov T (φ := φ') rfl rfl hφ rfl v).symm

local notation "MU" => g2cMu hcov T

theorem g2c_act (φ : C.Mor) (e : (MU).EObj) (h : (MU).base e = C.toGroupoidStr.src φ) {b : C.Obj}
    (ht : C.toGroupoidStr.tgt φ = b) :
    (MU).act φ e h = ⟨b, g2cTH hcov T φ h.symm ht e.2⟩ := by
  subst ht
  exact g2c_sigmaAct hcov T φ e h

/-! ### The objects of the charts -/

/-- **The vector of `e = (α, v)` in the chart `j` at `q`** along `χ : α → Ψ_j(q)`. -/
def g2cVal {j : κ} {q : (Ψ j).O} (χ : C.Mor) (e : (MU).EObj) (hs : C.toGroupoidStr.src χ = e.1)
    (ht : C.toGroupoidStr.tgt χ = (Ψ j).obj q) : (D j).rep.L q :=
  g2cIn hcov T χ hs ht e.2

/-- `L_i(q) ≃L μ(Ψ_i(q))`: the map of `ψ_{Ψ_i(q)}`. -/
def g2cFib (i : κ) (q : (Ψ i).O) : (D i).rep.L q ≃L[ℝ] (MU).V ((Ψ i).obj q) :=
  T.TE ⟨q, g2cPsi hcov ((Ψ i).obj q), g2cQ hcov ((Ψ i).obj q), g2cPsi_src hcov _, g2cPsi_tgt hcov _⟩

theorem g2cFib_apply (i : κ) (q : (Ψ i).O) (v : (D i).rep.L q) :
    g2cFib hcov T i q v = T.M (g2cPsi hcov ((Ψ i).obj q)) (g2cPsi_src hcov _)
      (g2cPsi_tgt hcov _) v := rfl

/-- `Ψ̄_i(k) = (Ψ_i(p k), M_ψ(ι k))`. -/
def g2cObj (i : κ) (k : (D i).K) : (MU).EObj :=
  ⟨(Ψ i).obj ((D i).p k), g2cFib hcov T i _ ((D i).fiber _ ⟨k, rfl⟩)⟩

theorem g2cObj_of_eq {i : κ} {k : (D i).K} {q : (Ψ i).O} (hk : (D i).p k = q) :
    g2cObj hcov T i k = ⟨(Ψ i).obj q, g2cFib hcov T i q ((D i).fiber q ⟨k, hk⟩)⟩ := by
  subst hk; rfl

/-- The vector of `Ψ̄_i(k)` along `χ : Ψ_i(p k) → Ψ_j(q')` is the image of `ι(k)`. -/
theorem g2cVal_obj {i j : κ} {k : (D i).K} {q : (Ψ i).O} (hk : (D i).p k = q) {q' : (Ψ j).O}
    (χ : C.Mor) (hs : C.toGroupoidStr.src χ = (g2cObj hcov T i k).1)
    (ht : C.toGroupoidStr.tgt χ = (Ψ j).obj q') :
    g2cVal hcov T χ (g2cObj hcov T i k) hs ht =
      T.M χ (hs.trans (congrArg (Ψ i).obj hk)) ht ((D i).fiber q ⟨k, hk⟩) := by
  subst hk
  have e : C.toGroupoidStr.src χ = C.toGroupoidStr.tgt
      (C.toGroupoidStr.inv (g2cPsi hcov ((Ψ i).obj ((D i).p k)))) := by
    rw [C.toGroupoidStr.tgt_inv, g2cPsi_src]; exact hs
  refine (T.M_comp _ _ _ _ _).trans (T.M_congr ?_ _ _ _)
  refine (C.toGroupoidStr.comp_assoc _ _ _ e (C.toGroupoidStr.src_inv _)).trans ?_
  rw [C.toGroupoidStr.inv_comp]
  exact GroupoidStr.comp_unit_of_eq (hs.trans (g2cPsi_src hcov _).symm)

/-- **A morphism `χ : α → Ψ_j(q)` maps `(α, v)` to `Ψ̄_j` of the point over `q` with the vector
of `(α, v)` along `χ`.** -/
theorem g2c_act_eq {j : κ} {q : (Ψ j).O} (χ : C.Mor) (e : (MU).EObj)
    (h : (MU).base e = C.toGroupoidStr.src χ) (ht : C.toGroupoidStr.tgt χ = (Ψ j).obj q) :
    (MU).act χ e h = g2cObj hcov T j ((D j).lift q (g2cVal hcov T χ e h.symm ht)) := by
  rw [g2c_act hcov T χ e h ht, g2cObj_of_eq hcov T ((D j).p_lift q _), gwIsoBun_fiber_lift]
  exact congrArg (Sigma.mk _) (g2c_M_in hcov T h.symm ht _ _ e.2).symm

theorem g2c_π_act (χ : C.Mor) (e : (MU).EObj) (h : (MU).base e = C.toGroupoidStr.src χ) :
    (MU).groupoid.π ((MU).act χ e h) = (MU).groupoid.π e :=
  ((GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(χ, e), h⟩ : (MU).EMor), rfl, rfl⟩).symm

/-- `Ψ̄_j(k) = Ψ̄_j(k')` only for `k = k'`. -/
theorem g2cObj_injective (j : κ) : Injective (g2cObj hcov T j) := by
  intro k k' h
  have h1 : (Ψ j).obj ((D j).p k) = (Ψ j).obj ((D j).p k') := congrArg Sigma.fst h
  have hp := (Ψ j).injective_obj h1
  refine (D j).ext hp ?_
  have key : ∀ (e e' : (MU).EObj) (_ : e = e') (χ : C.Mor) (hs : C.toGroupoidStr.src χ = e.1)
      (hs' : C.toGroupoidStr.src χ = e'.1) (q : (Ψ j).O) (ht : C.toGroupoidStr.tgt χ = (Ψ j).obj q),
      g2cVal hcov T χ e hs ht = g2cVal hcov T χ e' hs' ht := by
    rintro e _ rfl χ hs hs' q ht; rfl
  have h2 := key _ _ h (C.toGroupoidStr.unit ((Ψ j).obj ((D j).p k')))
    ((C.toGroupoidStr.src_unit _).trans h1.symm) (C.toGroupoidStr.src_unit _) ((D j).p k')
    (C.toGroupoidStr.tgt_unit _)
  have h3 := ((g2cVal_obj hcov T hp _ _ _).symm.trans h2).trans (g2cVal_obj hcov T rfl _ _ _)
  rw [T.M_unit rfl, T.M_unit rfl] at h3
  exact ((D j).fiber_of_eq k hp).symm.trans (congrArg Subtype.val h3)

/-- **Equality in `|E|`**: `|Ψ̄_i(k)| = |Ψ̄_j(k')|` iff `ι(k') = T_a(ι(k))` for a transition `a`
from `p(k)` to `p(k')`. -/
theorem g2c_π_eq_iff {i j : κ} (k : (D i).K) (k' : (D j).K) :
    (MU).groupoid.π (g2cObj hcov T i k) = (MU).groupoid.π (g2cObj hcov T j k') ↔
      ∃ (φ : C.Mor) (hs : C.toGroupoidStr.src φ = (Ψ i).obj ((D i).p k))
        (ht : C.toGroupoidStr.tgt φ = (Ψ j).obj ((D j).p k')),
        T.M φ hs ht ((D i).fiber _ ⟨k, rfl⟩) = (D j).fiber _ ⟨k', rfl⟩ := by
  constructor
  · intro h
    obtain ⟨⟨⟨φ, e⟩, he⟩, ha, hb⟩ := (GroupoidStr.π_eq_π_iff _).1 h
    change e = _ at ha
    subst ha
    have hb' : (MU).act φ (g2cObj hcov T i k) he = g2cObj hcov T j k' := hb
    have ht : C.toGroupoidStr.tgt φ = (Ψ j).obj ((D j).p k') := congrArg Sigma.fst hb'
    refine ⟨φ, he.symm, ht, ?_⟩
    rw [g2c_act_eq hcov T φ _ he ht] at hb'
    have h2 := g2cObj_injective hcov T j hb'
    refine Subtype.ext ?_
    have h3 := congrArg (D j).ι h2
    rw [(D j).ι_lift, g2cVal_obj hcov T rfl] at h3
    exact h3
  · rintro ⟨φ, hs, ht, hv⟩
    rw [← g2c_π_act hcov T φ (g2cObj hcov T i k) hs.symm, g2c_act_eq hcov T φ _ hs.symm ht,
      g2cVal_obj hcov T rfl, hv, gwIsoBun_lift_fiber]

/-- For one chart: `|Ψ̄_i(k)| = |Ψ̄_i(k')|` iff `k' = g k` for some `g ∈ G_i`. -/
theorem g2c_π_eq_iff_self {i : κ} (k k' : (D i).K) :
    (MU).groupoid.π (g2cObj hcov T i k) = (MU).groupoid.π (g2cObj hcov T i k') ↔
      ∃ g : (Ψ i).G, g • k = k' := by
  rw [g2c_π_eq_iff]
  constructor
  · rintro ⟨φ, hs, ht, hv⟩
    obtain ⟨g, hg, hφ⟩ := (Ψ i).toUniformizer.exists_smul_eq_mor hs ht
    refine ⟨g, (D i).ext (((D i).p_smul g k).trans hg) (((D i).ι_smul g k).trans ?_)⟩
    exact (T.M_smul g hφ.symm hs ht _).symm.trans (congrArg Subtype.val hv)
  · rintro ⟨g, rfl⟩
    refine ⟨(Ψ i).mor (g, (D i).p k), (Ψ i).src_mor _,
      ((Ψ i).tgt_mor _).trans (congrArg (Ψ i).obj ((D i).p_smul g k).symm), Subtype.ext ?_⟩
    exact (T.M_smul g rfl _ _ _).trans ((D i).ι_smul g k).symm

/-- `Ψ̄_i` is `G_i`-equivariant: `Ψ_i(g, p k)` maps `Ψ̄_i(k)` to `Ψ̄_i(g k)`. -/
theorem g2cObj_smul (i : κ) (g : (Ψ i).G) (k : (D i).K) :
    (MU).act ((Ψ i).mor (g, (D i).p k)) (g2cObj hcov T i k) ((Ψ i).src_mor (g, (D i).p k)).symm =
      g2cObj hcov T i (g • k) := by
  have ht : C.toGroupoidStr.tgt ((Ψ i).mor (g, (D i).p k)) = (Ψ i).obj ((D i).p (g • k)) :=
    ((Ψ i).tgt_mor _).trans (congrArg (Ψ i).obj ((D i).p_smul g k).symm)
  refine (g2c_act_eq hcov T _ _ _ ht).trans ?_
  refine congrArg _ ((D i).ext ((D i).p_lift _ _) (((D i).ι_lift _ _).trans ?_))
  refine (congrArg Subtype.val (g2cVal_obj hcov T rfl _ _ _)).trans ?_
  exact (T.M_smul g rfl _ _ _).trans ((D i).ι_smul g k).symm

end Mu

/-! ## 3. The topology of `|E|` and the transitions -/

section Top

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)

local notation "MU" => g2cMu hcov T

/-- The map `K_i → |E|`, `k ↦ |Ψ̄_i(k)|`. -/
abbrev g2cE (i : κ) (k : (D i).K) : (MU).groupoid.OrbitSpace :=
  (MU).groupoid.π (g2cObj hcov T i k)

/-- **The topology on `|E|`**: the finest one for which every `K_i → |E|` is continuous. -/
@[reducible] def g2cTopE : TopologicalSpace (MU).groupoid.OrbitSpace :=
  ⨆ i, TopologicalSpace.coinduced (g2cE hcov T i) inferInstance

theorem g2c_continuous_E (i : κ) : @Continuous _ _ _ (g2cTopE hcov T) (g2cE hcov T i) :=
  continuous_iSup_rng (i := i) continuous_coinduced_rng

theorem g2c_isOpen_iff (U : Set (MU).groupoid.OrbitSpace) :
    IsOpen[g2cTopE hcov T] U ↔ ∀ i, IsOpen (g2cE hcov T i ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

variable (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)

/-- **The bundle transition** `(a, k) ↦ T_a(k) ∈ K_j` on `s*K_i`. -/
def g2cTau (i j : κ) (z : MBPB S hmemS (D := D) i j) : (D j).K :=
  (D j).lift z.1.1.tgt (T.T i j z.1.1 ((D i).fiber _ ⟨z.1.2, z.2⟩))

/-- **The bundle form of the transitions**: every `g2cTau i j` is a strong bundle map covering `t`
and a local strong bundle isomorphism (Proposition 3.39 (1) on `M(Ψ_i, Ψ_j)`). -/
def G2cTrans : Prop :=
  ∀ i j, ∃ h : ((D i).B.pullback
      (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap).IsStrongBundleMap
      (D j).B (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt) (g2cTau T S hmemS i j),
    ∀ a : S.Tr (mbU S hmemS i) (mbU S hmemS j), ∃ (W : Set (S.Tr (mbU S hmemS i) (mbU S hmemS j)))
      (W' : Set (Ψ j).O), a ∈ W ∧ ((D i).B.pullback
        (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap).IsStrongBundleIsoOn
        (D j).B h W W'

theorem g2cTau_spec {i j : κ} (z : MBPB S hmemS (D := D) i j) :
    (MU).groupoid.π (g2cObj hcov T j (g2cTau T S hmemS i j z)) =
      (MU).groupoid.π (g2cObj hcov T i z.1.2) := by
  have hz : (D i).p z.1.2 = z.1.1.src := z.2
  have hs : (MU).base (g2cObj hcov T i z.1.2) = C.toGroupoidStr.src z.1.1.mor :=
    (congrArg (Ψ i).obj hz).trans z.1.1.src_mor.symm
  rw [← g2c_π_act hcov T z.1.1.mor (g2cObj hcov T i z.1.2) hs,
    g2c_act_eq hcov T _ _ hs z.1.1.tgt_mor, g2cVal_obj hcov T hz]
  rfl

/-- **The image of an open set of `K_i` in `|E|` is open**, under the continuity of the
transitions. -/
theorem g2c_isOpenMap_E (hc : ∀ i j, Continuous (g2cTau T S hmemS (D := D) i j)) (i : κ) :
    @IsOpenMap _ _ _ (g2cTopE hcov T) (g2cE hcov T i) := by
  intro W hW
  rw [g2c_isOpen_iff]
  intro j
  have he : g2cE hcov T j ⁻¹' (g2cE hcov T i '' W) =
      pullbackProj' (D j).p (fun a : S.Tr (mbU S hmemS j) (mbU S hmemS i) => a.src) ''
        (g2cTau T S hmemS j i ⁻¹' W) := by
    ext k'
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨k, hk, hkk⟩
      obtain ⟨φ, hs, ht, hv⟩ := (g2c_π_eq_iff hcov T k' k).1 hkk.symm
      let a : S.Tr (mbU S hmemS j) (mbU S hmemS i) :=
        (⟨(D j).p k', φ, (D i).p k, hs, ht⟩ : (Ψ j).toUniformizer.Trans (Ψ i).toUniformizer)
      refine ⟨⟨(a, k'), rfl⟩, ?_, rfl⟩
      change g2cTau T S hmemS j i ⟨(a, k'), rfl⟩ ∈ W
      convert hk using 1
      refine (D i).ext ((D i).p_lift _ _) ?_
      exact ((D i).ι_lift _ _).trans (congrArg Subtype.val hv)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, g2cTau_spec hcov T S hmemS z⟩
  rw [he]
  exact mb_isOpenMap_pullbackProj' (D j).B.continuous
    (S.isLocalScDiffeo_trSrc _ _).isOpenMap _ ((hW.preimage (hc j i)))

/-! ### The transitions from local data -/

/-- **Local data at `a ∈ M(Ψ_i, Ψ_j)`**: an open neighbourhood `N` of `a`, a set `V ⊂ O_i`, and a
local strong bundle isomorphism `Θ : K_i|V → K_j|V'` over `θ`, such that every `b ∈ N` has
`s(b) ∈ V`, `t(b) = θ(s b)`, and `Θ = T_b` over `s(b)`. -/
def G2cLocalData (i j : κ) (a : S.Tr (mbU S hmemS i) (mbU S hmemS j)) : Prop :=
  ∃ (N : Set (S.Tr (mbU S hmemS i) (mbU S hmemS j))) (V : Set (Ψ i).O) (V' : Set (Ψ j).O)
    (θ : (Ψ i).O → (Ψ j).O) (Θ : (D i).K → (D j).K),
    IsOpen N ∧ a ∈ N ∧ MBLocIso (D i).B (D j).B θ Θ V V' ∧
    ∀ b ∈ N, b.src ∈ V ∧ b.tgt = θ b.src ∧ ∀ (k : (D i).K) (hk : (D i).p k = b.src),
        Θ k = (D j).lift b.tgt (T.T i j b ((D i).fiber _ ⟨k, hk⟩))

variable {T S hmemS}

theorem g2cTau_covers (i j : κ) (z : MBPB S hmemS (D := D) i j) :
    (D j).p (g2cTau T S hmemS i j z) = (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt)
      (pullbackProj (D i).p (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.src) z) :=
  (D j).p_lift _ _

theorem g2cTau_isLinear (i j : κ) (x : S.Tr (mbU S hmemS i) (mbU S hmemS j)) :
    IsLinearMap ℝ (fiberRestrict (pullbackProj (D i).p
      (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.src)) (D j).p
      (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt) (g2cTau T S hmemS i j)
      (g2cTau_covers i j) x) := by
  have hpp := (D i).B.isStrongBundleMap_pullbackProj'
    (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap
  let L : _ →ₗ[ℝ] (D j).p ⁻¹' {x.tgt} :=
    (((D j).fiber x.tgt).symm.toLinearEquiv.toLinearMap.comp
      ((T.T i j x).toLinearMap.comp
        ((D i).fiber x.src).toLinearEquiv.toLinearMap)).comp (hpp.fiberLinearMap x)
  refine isLinearMap_fiber_of_eq rfl _ L (fun v => ?_) L.isLinear
  obtain ⟨z, hz⟩ := v
  change _ = x at hz
  subst hz
  rfl

theorem g2cTau_mapsTo_one (hloc : ∀ i j a, G2cLocalData T S hmemS i j a) (i j : κ) :
    MapsTo (g2cTau T S hmemS i j)
      ((D i).B.pullback (S.isLocalScDiffeo_trSrc (mbU S hmemS i)
        (mbU S hmemS j)).isScSmoothMap).oneSet (D j).B.oneSet := by
  have hpp := (D i).B.isStrongBundleMap_pullbackProj'
    (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap
  intro z hz
  obtain ⟨N, V, V', θ, Θ, hNo, haN, hl, hΘ⟩ := hloc i j z.1.1
  obtain ⟨Φ₁, Ψ₁, hΦ₁, -⟩ := hl.one
  obtain ⟨haV, -, h3⟩ := hΘ _ haN
  have e : g2cTau T S hmemS i j z = Θ z.1.2 := (h3 z.1.2 z.2).symm
  rw [e]
  have h1 := hpp.mapsTo_oneSet hz
  have hu : (D i).p ((D i).B.oneVal ((D i).B.oneMk _ h1)) ∈ V := by
    rw [StrongBundle.oneVal_oneMk]; change (D i).p z.1.2 ∈ V; rw [z.2]; exact haV
  have := hΦ₁ _ hu
  rw [StrongBundle.oneVal_oneMk] at this
  change Θ (pullbackProj' (D i).p (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.src) z) ∈ _
  rw [← this]
  exact (D j).B.oneVal_mem _

/-- **`G2cTrans` from local data.** -/
theorem g2c_trans_of_local (hloc : ∀ i j a, G2cLocalData T S hmemS i j a) :
    G2cTrans T S hmemS := by
  intro i j
  have hsd := S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)
  have hpp := (D i).B.isStrongBundleMap_pullbackProj' hsd.isScSmoothMap
  have hmo := g2cTau_mapsTo_one hloc i j
  have h : ((D i).B.pullback hsd.isScSmoothMap).IsStrongBundleMap (D j).B
      (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt) (g2cTau T S hmemS i j) := by
    refine isStrongBundleMap_of_local (g2cTau_covers i j) (g2cTau_isLinear i j) hmo fun a => ?_
    obtain ⟨N, V, V', θ, Θ, hNo, haN, hl, hΘ⟩ := hloc i j a
    obtain ⟨Ψ0, hΨ0⟩ := hl.zero
    obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := hl.one
    refine ⟨N, hNo, haN, ?_, ?_⟩
    · have hpre := hNo.preimage ((D i).B.pullback hsd.isScSmoothMap).continuous
      refine (hΨ0.isScSmoothOn.comp (hpp.isScSmoothMap.mono hpre (subset_univ _))
        fun z hz => ?_).congr fun z hz => (hΘ _ hz).2.2 z.1.2 z.2
      change (D i).p z.1.2 ∈ V
      rw [z.2]; exact (hΘ _ hz).1
    · have hpre := hNo.preimage (((D i).B.pullback hsd.isScSmoothMap).continuous.comp
        ((D i).B.pullback hsd.isScSmoothMap).continuous_oneVal)
      refine (hd.isScSmoothOn.comp (hpp.isScSmoothMap_one.mono hpre (subset_univ _))
        fun u hu => ?_).congr fun u hu => ?_
      · change (D i).p ((D i).B.oneVal (oneRestrict _ _ _ hpp.mapsTo_oneSet u)) ∈ V
        rw [oneVal_oneRestrict]
        exact ((((D i).B.pullback hsd.isScSmoothMap).oneVal u).2).symm ▸ (hΘ _ hu).1
      · apply (D j).B.oneVal_injective
        have hu' : (D i).p ((D i).B.oneVal (oneRestrict _ _ _ hpp.mapsTo_oneSet u)) ∈ V := by
          rw [oneVal_oneRestrict]
          exact ((((D i).B.pullback hsd.isScSmoothMap).oneVal u).2).symm ▸ (hΘ _ hu).1
        rw [Function.comp_apply, hΦ₁ _ hu', oneVal_oneRestrict, oneVal_oneRestrict]
        exact (hΘ _ hu).2.2 _ (((D i).B.pullback hsd.isScSmoothMap).oneVal u).2
  refine ⟨h, fun a => ?_⟩
  obtain ⟨N, V, V', θ, Θ, hNo, haN, hl, hΘ⟩ := hloc i j a
  obtain ⟨W, W', σ, haW, hd⟩ := hsd a
  have hd₀ := hd.restrict (hd.isOpen_source.inter hNo) inter_subset_left
  have hi₁ := MBLocIso.of_isoOn ((D i).B.isStrongBundleIsoOn_pullbackProj' hsd.isScSmoothMap hd₀ a)
  have hsub : W' ∩ σ ⁻¹' (W ∩ N) ⊆ V := fun x hx => by
    have h2 := (hΘ _ hx.2.2).1
    rw [hd₀.right_inv x hx] at h2
    exact h2
  have hi := (hl.restrict hd₀.isOpen_target hsub).comp hi₁
  have hi' := hi.congr (f₁ := fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.tgt)
    (Φ₁ := g2cTau T S hmemS i j) (fun b hb => ((hΘ b hb.2).2.1).symm)
    fun z hz => (hΘ _ hz.2).2.2 z.1.2 z.2
  exact ⟨W ∩ N, _, ⟨haW, haN⟩, hi'.toIsoOn h⟩

end Top

end GWMemoir
