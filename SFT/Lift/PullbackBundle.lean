import SFT.Lift.TotalProperties
import SFT.Building.BundleOverCategory

/-!
# The pull-back of a strong bundle to the category of elements

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 17.7.1–17.7.4 and 16.3.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.
Let `D` be a finite functor on `C` with a local system (`LocalSystem`), so that `∫D` has a polyfold structure and `∫D → C` is a covering, and let `μ : C → Ban` be a functor with charts
(`BundleChartOver`), so that `|E_μ| → |C|` is a strong polyfold bundle (`bundleClass`).

* **`pullBan P μ`**: the functor `μ ∘ P` for a functor `P` of groupoidal categories; `down`: the map `E_{μ ∘ P} → E_μ`; `natural_pull`: a natural family `σ(α) ∈ μ(α)` gives the natural family `σ(P(e))`.
* `BundleChartOver.sheetChart`: a chart `K → O` over `Ψ` is a chart of `μ ∘ P` over `Ψ_d`, with the action of the stabilizer `G_d`.
* **`LocalSystem.Choice.pullCharts`**, **`hasBundleTransitions_pull`**: the charts over the uniformizers of `∫D` which come from the given charts, and their transitions.
* **`LocalSystem.Choice.pullBundle`**: the strong polyfold bundle over `|∫D|`. **`LocalSystem.Choice.pullSection`**: the section `[(α, d)] ↦ [(α, d), σ(α)]`.
* **`solutionSet_pullSection`**: its zero set is the preimage of the zero set of `[α] ↦ [(α, σ(α))]`.
* **`LocalSystem.isProperMap_totalProj`**: `|∫D| → |C|` is proper. So the preimage of a compact part of the zero set is compact (`isCompact_preimage_solutions`).

The charts need not be given over all uniformizers of `C`; a family whose footprints cover `|C|` is enough. For this the choice of the pairs in the polyfold structure of `∫D` has to prefer the uniformizers of
the family (`Choice.Prefers`). Such a choice always exists (`exists_choice_prefers`), and if the family contains all uniformizers, then every choice has this property (`prefers_of_surjective`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

universe u

namespace SFT

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle
open GWMemoir

/-! ## 1. The pull-back of a functor into Banach spaces -/

section Pull

variable {A B : GroupoidalCategory.{u}} (P : GroupoidFunctor A.toGroupoidStr B.toGroupoidStr) (μ : BanachFunctor B)

/-- `μ(α) = μ(β)` for `α = β`. -/
def castW {α β : B.Obj} (h : α = β) : μ.V α ≃L[ℝ] μ.V β where
  toFun := cast (congrArg μ.V h)
  invFun := cast (congrArg μ.V h.symm)
  map_add' x y := by subst h; rfl
  map_smul' c x := by subst h; rfl
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

/-- The map `(α, v) ↦ (P(α), v)`. -/
def downE (e : Σ α : A.Obj, μ.V (P.obj α)) : μ.EObj := ⟨P.obj e.1, e.2⟩

variable {P μ} in
theorem downE_ext {e e' : Σ α : A.Obj, μ.V (P.obj α)} (h : e.1 = e'.1) (h' : downE P μ e = downE P μ e') : e = e' := by
  obtain ⟨α, v⟩ := e
  obtain ⟨β, w⟩ := e'
  obtain rfl : α = β := h
  exact congrArg _ (eq_of_heq (Sigma.mk.inj h').2)

/-- The map `μ(P(φ))`. -/
def pullMap (φ : A.Mor) : μ.V (P.obj (A.toGroupoidStr.src φ)) ≃L[ℝ] μ.V (P.obj (A.toGroupoidStr.tgt φ)) :=
  ((castW μ (P.src_mor φ).symm).trans (μ.map (P.mor φ))).trans (castW μ (P.tgt_mor φ))

theorem mk_cast {α β : B.Obj} (h : α = β) (v : μ.V α) : (⟨β, castW μ h v⟩ : Σ α, μ.V α) = ⟨α, v⟩ := by subst h; rfl

theorem downE_sigmaAct (φ : A.Mor) (e : Σ α : A.Obj, μ.V (P.obj α)) (h : e.1 = A.toGroupoidStr.src φ) :
    downE P μ (sigmaAct A.toGroupoidStr.src A.toGroupoidStr.tgt (fun φ => pullMap P μ φ) φ e h) = μ.act (P.mor φ) (downE P μ e) ((congrArg P.obj h).trans (P.src_mor φ).symm) := by
  obtain ⟨α, v⟩ := e
  obtain rfl : α = A.toGroupoidStr.src φ := h
  refine (mk_cast μ (P.tgt_mor φ) _).trans ?_
  exact act_congr rfl (mk_cast μ (P.src_mor φ).symm v) rfl _

/-- **The functor `μ ∘ P`.** -/
def pullBan : BanachFunctor A where
  V α := μ.V (P.obj α)
  map φ := pullMap P μ φ
  act_unit e h := by
    refine downE_ext (A.toGroupoidStr.tgt_unit _) ((downE_sigmaAct P μ _ e h).trans ?_)
    have h1 : μ.base (downE P μ e) = B.toGroupoidStr.src (B.toGroupoidStr.unit (P.obj e.1)) := (B.toGroupoidStr.src_unit _).symm
    exact (act_congr (P.mor_unit e.1) rfl _ h1).trans (act_unit' (α := P.obj e.1) _ h1)
  act_comp φ ψ hφψ e h := by
    refine downE_ext (A.toGroupoidStr.tgt_comp φ ψ hφψ) ((downE_sigmaAct P μ _ e _).trans ?_)
    have hc : B.toGroupoidStr.src (P.mor φ) = B.toGroupoidStr.tgt (P.mor ψ) := by rw [P.src_mor, P.tgt_mor, hφψ]
    have h1 : μ.base (downE P μ e) = B.toGroupoidStr.src (B.toGroupoidStr.comp (P.mor φ) (P.mor ψ)) := by
      rw [B.toGroupoidStr.src_comp _ _ hc, P.src_mor]; exact congrArg P.obj h
    refine (act_congr (P.mor_comp φ ψ hφψ) rfl _ h1).trans ((act_comp' _ _ hc _ h1).trans ?_)
    refine Eq.trans ?_ (downE_sigmaAct P μ φ _ hφψ.symm).symm
    exact act_congr rfl (downE_sigmaAct P μ ψ e h).symm _ _

/-- **The map `E_{μ ∘ P} → E_μ`**, `(α, v) ↦ (P(α), v)`. -/
def down (e : (pullBan P μ).EObj) : μ.EObj := downE P μ e

theorem down_act (φ : A.Mor) (e : (pullBan P μ).EObj) (h : (pullBan P μ).base e = A.toGroupoidStr.src φ) :
    down P μ ((pullBan P μ).act φ e h) = μ.act (P.mor φ) (down P μ e) ((congrArg P.obj h).trans (P.src_mor φ).symm) := downE_sigmaAct P μ φ e h

variable {P μ} in
theorem down_ext {e e' : (pullBan P μ).EObj} (h : (pullBan P μ).base e = (pullBan P μ).base e') (h' : down P μ e = down P μ e') : e = e' := downE_ext h h'

/-- **A natural family of vectors `σ(α) ∈ μ(α)` gives the natural family `σ(P(e))`.** -/
theorem natural_pull {σ : ∀ α : B.Obj, μ.V α} (hσ : ∀ φ : B.Mor, μ.map φ (σ (B.toGroupoidStr.src φ)) = σ (B.toGroupoidStr.tgt φ)) (φ : A.Mor) :
    (pullBan P μ).map φ (σ (P.obj (A.toGroupoidStr.src φ))) = σ (P.obj (A.toGroupoidStr.tgt φ)) := by
  have key : ∀ {α β : B.Obj} (h : α = β), castW μ h (σ α) = σ β := by rintro α _ rfl; rfl
  change castW μ (P.tgt_mor φ) (μ.map (P.mor φ) (castW μ (P.src_mor φ).symm (σ _))) = _
  rw [key, hσ, key]

end Pull

/-! ## 2. The charts over `Ψ_d` -/

namespace BundleChartOver

section Secs

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {Ψ : C.LocalUniformizer} (E : BundleChartOver μ Ψ)

/-- The section `q ↦ Ψ̄(q, ·)⁻¹(σ(Ψ(q)))` of the chart given by a family of vectors. -/
def secOf (σ : ∀ α : C.Obj, μ.V α) (q : Ψ.O) : E.K := E.lift q (μ.objMk _ (σ (Ψ.obj q))) rfl

theorem obj_secOf (σ : ∀ α : C.Obj, μ.V α) (q : Ψ.O) : E.obj (E.secOf σ q) = μ.objMk _ (σ (Ψ.obj q)) := E.obj_lift _ _ _

theorem eq_secOf {σ : ∀ α : C.Obj, μ.V α} {s : Ψ.O → E.K} (h : ∀ q, E.obj (s q) = μ.objMk _ (σ (Ψ.obj q))) : s = E.secOf σ :=
  funext fun q => E.obj_injective ((h q).trans (E.obj_secOf σ q).symm)

end Secs

variable {C : GCT.{1}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} {L : LocalSystem S D} {hcov : S.HasCoveringUniformizers} {μ : BanachFunctor C.toGroupoidalCategory}

/-- **The functor `(α, d) ↦ μ(α)` on `∫D`.** -/
abbrev _root_.SFT.LocalSystem.pullF (L : LocalSystem S D) (hcov : S.HasCoveringUniformizers) (μ : BanachFunctor C.toGroupoidalCategory) : BanachFunctor (L.total hcov).toGroupoidalCategory :=
  pullBan (L.totalProj hcov) μ

/-- **The chart `K → O` over `Ψ_d`**: the same strong bundle, with the action of the stabilizer of `d`. -/
def sheetChart {Ψ : S.Unif} (E : BundleChartOver μ Ψ.1) (d : L.Sh Ψ) : BundleChartOver (L.pullF hcov μ) (L.sheet hcov Ψ d) :=
  { K := E.K
    topK := E.topK
    t2K := E.t2K
    paraK := E.paraK
    p := E.p
    addK := E.addK
    modK := E.modK
    B := E.B
    actK := (inferInstance : MulAction (MulAction.stabilizer Ψ.1.G d) E.K)
    p_smul := fun g k => E.p_smul g.1 k
    isStrongBundleMap_smul := fun g => E.isStrongBundleMap_smul g.1
    fiber := E.fiber
    obj_smul := fun g k => by
      refine down_ext ?_ ((down_act (L.totalProj hcov) μ _ _ _).trans (E.obj_smul g.1 k))
      refine ((L.sheet hcov Ψ d).tgt_mor (g, E.p k)).trans ?_
      exact congrArg (L.pt Ψ d) (E.p_smul g.1 k).symm }

theorem down_obj_sheetChart {Ψ : S.Unif} (E : BundleChartOver μ Ψ.1) (d : L.Sh Ψ) (k : E.K) : down (L.totalProj hcov) μ ((sheetChart (hcov := hcov) E d).obj k) = E.obj k := rfl

/-! ## 3. The transitions -/

/-- **The transitions of two charts near `a₀`** are given by a local strong bundle isomorphism `Θ`, which acts on the fibre over `s(b)` as the transition `b` does. Compare `HasBundleTransitions`. -/
def TransNear {Ψ Ψ' : C.LocalUniformizer} [TopologicalSpace (Ψ.Trans Ψ')] (E : BundleChartOver μ Ψ) (E' : BundleChartOver μ Ψ') (a₀ : Ψ.Trans Ψ') : Prop :=
  ∃ (N : Set (Ψ.Trans Ψ')) (V : Set Ψ.O) (V' : Set Ψ'.O) (θ : Ψ.O → Ψ'.O) (Θ : E.K → E'.K),
    IsOpen N ∧ a₀ ∈ N ∧ MBLocIso E.B E'.B θ Θ V V' ∧ ∀ b ∈ N, b.src ∈ V ∧ b.tgt = θ b.src ∧ ∀ (k : E.K) (hk : E.p k = b.src), Θ k = trans E E' b k hk

/-- The same condition for two uniformizers of `S`, with the topology of `M(Ψ, Ψ')`. -/
def TransAt (S : C.PolyfoldConstruction) {Ψ Ψ' : S.Unif} (E : BundleChartOver μ Ψ.1) (E' : BundleChartOver μ Ψ'.1) (a₀ : S.Tr Ψ Ψ') : Prop :=
  letI : TopologicalSpace (Ψ.1.Trans Ψ'.1) := (inferInstance : TopologicalSpace (S.Tr Ψ Ψ'))
  TransNear E E' a₀

theorem hasBundleTransitions_iff {κ : Type*} {Ψ : κ → S.Unif} (E : ∀ i, BundleChartOver μ (Ψ i).1) :
    HasBundleTransitions E ↔ ∀ (i j : κ) (a₀ : S.Tr (Ψ i) (Ψ j)), TransAt S (E i) (E j) a₀ := Iff.rfl

/-- A chart over `Ψ`, as a chart over an equal uniformizer. -/
def castChart {Ψ : S.Unif} (E : BundleChartOver μ Ψ.1) : ∀ Ψ' : S.Unif, Ψ' = Ψ → BundleChartOver μ Ψ'.1
  | _, rfl => E

theorem transNear_castChart {Ψ₁ Ψ₂ : S.Unif} {E₁ : BundleChartOver μ Ψ₁.1} {E₂ : BundleChartOver μ Ψ₂.1} (H : ∀ a₀ : S.Tr Ψ₁ Ψ₂, TransAt S E₁ E₂ a₀) :
    ∀ (Ψ₁' Ψ₂' : S.Unif) (h₁ : Ψ₁' = Ψ₁) (h₂ : Ψ₂' = Ψ₂) (a₀ : S.Tr Ψ₁' Ψ₂'), TransAt S (castChart E₁ Ψ₁' h₁) (castChart E₂ Ψ₂' h₂) a₀
  | _, _, rfl, rfl => H

/-- The chart over a uniformizer `Φ = Ψ_d`. -/
def sheetChartOf (i : L.Idx) (E : BundleChartOver μ i.1.1) : ∀ Φ : (L.total hcov).LocalUniformizer, Φ = L.sheet hcov i.1 i.2 → BundleChartOver (L.pullF hcov μ) Φ
  | _, rfl => sheetChart E i.2

theorem trans_sheetChart {Ψ Ψ' : S.Unif} (E : BundleChartOver μ Ψ.1) (E' : BundleChartOver μ Ψ'.1) (d : L.Sh Ψ) (d' : L.Sh Ψ') (b : L.STr Ψ Ψ' d d') (k : E.K) (hk : E.p k = b.src) :
    trans (Ψ := L.sheet hcov Ψ d) (Ψ' := L.sheet hcov Ψ' d') (sheetChart E d) (sheetChart E' d') b k hk = trans E E' b.base k hk := by
  refine E'.obj_injective (Eq.trans ?_ (obj_trans (D := E) (D' := E') b.base k hk).symm)
  have h := congrArg (down (L.totalProj hcov) μ) (obj_trans (Ψ := L.sheet hcov Ψ d) (Ψ' := L.sheet hcov Ψ' d') (D := sheetChart E d) (D' := sheetChart E' d') b k hk)
  exact h.trans (down_act (L.totalProj hcov) μ _ _ _)

/-- **The transitions of the charts over `Ψ_d` and `Ψ'_{d'}`** come from those over `Ψ` and `Ψ'`. -/
theorem transNear_sheetChartOf (i j : L.Idx) {E : BundleChartOver μ i.1.1} {E' : BundleChartOver μ j.1.1} (H : ∀ a₀ : S.Tr i.1 j.1, TransAt S E E' a₀) :
    ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2) (a₀ : Φ.Trans Φ'),
      letI := L.stopOf hcov i j Φ Φ' h h'
      TransNear (sheetChartOf i E Φ h) (sheetChartOf j E' Φ' h') a₀
  | _, _, rfl, rfl => fun a₀ => by
    obtain ⟨N, V, V', θ, Θ, hN, ha, hl, hΘ⟩ := H (LocalSystem.STr.base (L := L) (d := i.2) (d' := j.2) a₀)
    have hNo : IsOpen (X := L.STr i.1 j.1 i.2 j.2) (LocalSystem.STr.base ⁻¹' N) := hN.preimage (continuousOn_univ.1 (L.sheet_isLocalScDiffeo_base i.1 j.1 i.2 j.2).isScSmoothMap.continuousOn)
    refine ⟨LocalSystem.STr.base (L := L) (d := i.2) (d' := j.2) ⁻¹' N, V, V', θ, Θ, hNo, ha, hl, fun b hb => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΘ _ hb
    exact ⟨h1, h2, fun k hk => (h3 k hk).trans (trans_sheetChart E E' i.2 j.2 b k hk).symm⟩

end BundleChartOver

namespace LocalSystem

/-! ## 4. The projection `|∫D| → |C|` is proper -/

section Proper

variable {C : GCT.{u}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} (L : LocalSystem S D) (hcov : S.HasCoveringUniformizers)

/-- The fibres of `|∫D| → |C|` are finite. -/
theorem finite_fiber_totalProj (z : C.toGroupoidStr.OrbitSpace) : ((L.totalProj hcov).orbitMap ⁻¹' {z}).Finite := by
  induction z using Quotient.inductionOn with | h α => ?_
  have := L.finite_V hcov α
  refine (Set.finite_range fun d : D.V α => D.groupoid.π (D.objMk α d)).subset fun w hw => ?_
  induction w using Quotient.inductionOn with | h e => ?_
  obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 (show C.toGroupoidStr.π e.1 = C.toGroupoidStr.π α from hw)
  subst h2
  exact ⟨(D.act φ e h1.symm).2, (GroupoidStr.π_eq_π_iff _).2 (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, rfl⟩).symm⟩

/-- **The projection `|∫D| → |C|` is proper**, also if some fibres are empty. -/
theorem isProperMap_totalProj : IsProperMap (L.totalProj hcov).orbitMap := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨L.continuous_proj, fun A hA => ?_, fun z => (L.finite_fiber_totalProj hcov z).isCompact⟩
  let _ := L.topE
  have hpre : ∀ Ψ : S.Unif, (fun x => C.toGroupoidStr.π (Ψ.1.obj x)) ⁻¹' ((L.totalProj hcov).orbitMap '' A) = ⋃ d : L.Sh Ψ, L.q Ψ d ⁻¹' A := fun Ψ => by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, hw, h⟩
      induction w using Quotient.inductionOn with | h e => ?_
      obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 (show C.toGroupoidStr.π e.1 = C.toGroupoidStr.π (Ψ.1.obj x) from h)
      obtain ⟨d, hd⟩ := exists_pt (L := L) (Ψ := Ψ) (x := x) (e := D.act φ e h1.symm) h2
      refine ⟨d, ?_⟩
      have : L.q Ψ d x = D.groupoid.π e := ((GroupoidStr.π_eq_π_iff _).2 (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, hd.symm⟩)).symm
      exact (congrArg (· ∈ A) this).mpr hw
    · rintro ⟨d, hd⟩
      exact ⟨_, hd, rfl⟩
  rw [← isOpen_compl_iff]
  have he : ((L.totalProj hcov).orbitMap '' A)ᶜ = ⋃ Ψ : S.Unif, (fun x => C.toGroupoidStr.π (Ψ.1.obj x)) '' ((fun x => C.toGroupoidStr.π (Ψ.1.obj x)) ⁻¹' ((L.totalProj hcov).orbitMap '' A))ᶜ := by
    ext z
    simp only [mem_iUnion, mem_image, mem_compl_iff, mem_preimage]
    constructor
    · intro hz
      obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ z)
      obtain ⟨x, rfl⟩ := Ψ.1.mem_footprint_iff.1 hΨ
      exact ⟨Ψ, x, hz, rfl⟩
    · rintro ⟨Ψ, x, hx, rfl⟩
      exact hx
  rw [he]
  refine isOpen_iUnion fun Ψ => Ψ.1.isOpenMap_π_obj _ (isOpen_compl_iff.2 ?_)
  rw [hpre]
  have := L.fin Ψ
  exact isClosed_iUnion_of_finite fun d => hA.preimage (L.continuous_q Ψ d)

/-- **The preimage in `|∫D|` of a compact subset of `|C|` is compact.** -/
theorem isCompact_preimage_totalProj {K : Set C.toGroupoidStr.OrbitSpace} (hK : IsCompact K) : IsCompact ((L.totalProj hcov).orbitMap ⁻¹' K) := (L.isProperMap_totalProj hcov).isCompact_preimage hK

end Proper

/-! ## 5. The bundle over `∫D` -/

open BundleChartOver

variable {C : GCT.{1}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} {L : LocalSystem S D} {hcov : S.HasCoveringUniformizers} (c : L.Choice hcov)
  {μ : BanachFunctor C.toGroupoidalCategory} {κ : Type*} {Ψ : κ → S.Unif}

/-- **The choice of the pairs prefers the family `Ψ`**: if a uniformizer of `∫D` is of the form `(Ψ i)_d`, then the chosen pair is of this form. -/
def Choice.Prefers (Ψ : κ → S.Unif) : Prop := ∀ (Φ : c.polyfold.Unif) (i : κ) (d : L.Sh (Ψ i)), Φ.1 = L.sheet hcov (Ψ i) d → ∃ j, c.under Φ = Ψ j

variable (L hcov) in
/-- **Such a choice exists for every family.** -/
theorem exists_choice_prefers (Ψ : κ → S.Unif) : ∃ c : L.Choice hcov, c.Prefers Ψ := by
  obtain ⟨c, hc⟩ := L.exists_choice hcov {j | ∃ i, j.1 = Ψ i}
  exact ⟨c, fun Φ i d h => hc Φ ⟨⟨Ψ i, d⟩, ⟨i, rfl⟩, h⟩⟩

/-- If the family contains all uniformizers of `C`, every choice prefers it. -/
theorem prefers_of_surjective (h : Surjective Ψ) : c.Prefers Ψ := fun Φ _ _ _ => (h (c.under Φ)).imp fun _ => Eq.symm

/-- The uniformizers of `∫D` over a member of the family `Ψ`. -/
def Choice.PIdx (Ψ : κ → S.Unif) := {Φ : c.polyfold.Unif // ∃ i, c.under Φ = Ψ i}

/-- They form a family of uniformizers. -/
def Choice.pUnif (Ψ : κ → S.Unif) (k : c.PIdx Ψ) : c.polyfold.Unif := k.1

/-- The member of the family `Ψ` under a uniformizer of `∫D`. -/
def Choice.ix (k : c.PIdx Ψ) : κ := k.2.choose

theorem Choice.ix_spec (k : c.PIdx Ψ) : c.under (c.pUnif Ψ k) = Ψ (c.ix k) := k.2.choose_spec

/-- **The charts over the uniformizers of `∫D`** which come from the charts `E i` over the `Ψ i`. -/
def Choice.pullCharts (E : ∀ i, BundleChartOver μ (Ψ i).1) (k : c.PIdx Ψ) : BundleChartOver (L.pullF hcov μ) (c.pUnif Ψ k).1 :=
  sheetChartOf (c.idx (c.pUnif Ψ k)) (castChart (E (c.ix k)) _ (c.ix_spec k)) _ (c.spec (c.pUnif Ψ k))

/-- **The transitions of these charts are local strong bundle isomorphisms.** -/
theorem hasBundleTransitions_pull {E : ∀ i, BundleChartOver μ (Ψ i).1} (H : HasBundleTransitions E) : HasBundleTransitions (S := c.polyfold) (Ψ := c.pUnif Ψ) (c.pullCharts E) := fun k l a₀ =>
  transNear_sheetChartOf (c.idx (c.pUnif Ψ k)) (c.idx (c.pUnif Ψ l)) (transNear_castChart (H (c.ix k) (c.ix l)) _ _ (c.ix_spec k) (c.ix_spec l)) _ _ (c.spec _) (c.spec _) a₀

variable {c} in
/-- The uniformizers over the family `Ψ` cover `|∫D|` if the family covers `|C|`. -/
theorem isCovering_pull (hc : c.Prefers Ψ) (hΨ : IsCovering Ψ) : IsCovering (S := c.polyfold) (c.pUnif Ψ) := fun e => by
  obtain ⟨i, q, h⟩ := hΨ e.1
  obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 h
  obtain ⟨d, hd⟩ := exists_pt (L := L) (Ψ := Ψ i) (x := q) (e := D.act φ e h1.symm) h2
  let Φ : c.polyfold.Unif := ⟨L.sheet hcov (Ψ i) d, c.sheet_mem (Ψ i) d⟩
  exact ⟨⟨Φ, hc Φ i d rfl⟩, q, (GroupoidStr.π_eq_π_iff _).2 (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, hd.symm⟩)⟩

theorem obj_eq_pt (i : L.Idx) : ∀ (Φ : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (q : Φ.O), Φ.obj q = L.pt i.1 i.2 (L.downO hcov i Φ h q)
  | _, rfl, _ => rfl

theorem mem_F_pull (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q)) (k : c.PIdx Ψ) (q : (c.pUnif Ψ k).1.O) : (c.pUnif Ψ k).1 ∈ c.polyfold.F ((c.pUnif Ψ k).1.obj q) := by
  have h := obj_eq_pt _ _ (c.spec (c.pUnif Ψ k)) q
  refine ⟨c.idx (c.pUnif Ψ k), ?_, ⟨_, h.symm⟩, c.spec _⟩
  have key : ∀ (Ψ₀ : S.Unif), Ψ₀ = Ψ (c.ix k) → ∀ x, Ψ₀.1 ∈ S.F (Ψ₀.1.obj x) := by rintro _ rfl; exact hF _
  exact (congrArg S.F (congrArg D.base h)).symm ▸ key _ (c.ix_spec k) _

section Bundle

variable {c} (E : ∀ i, BundleChartOver μ (Ψ i).1) (H : HasBundleTransitions E) (hc : c.Prefers Ψ) (hΨ : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))

/-- The category of the pairs `((α, d), v)`, `v ∈ μ(α)`, with its topology (Definition 17.7.1). -/
abbrev pullGCT : (L.total hcov).VectorBundle := bundleGCT (S := c.polyfold) (Ψ := c.pUnif Ψ) (c.pullCharts E) (hasBundleTransitions_pull c H).isBundleTrans (isCovering_pull hc hΨ)

/-- **The strong polyfold bundle over `|∫D|`** which is the pull-back of `|E_μ| → |C|` (Definitions 17.7.4 and 16.3.4). -/
def pullBundle : StrongPolyfoldBundle (pullGCT E H hc hΨ).proj.orbitMap :=
  bundleClass (S := c.polyfold) (Ψ := c.pUnif Ψ) (c.pullCharts E) (hasBundleTransitions_pull c H).isBundleTrans (isCovering_pull hc hΨ) (c.isZhou hZ) (c.isEffective hE) (mem_F_pull c hF)

/-- It lies over the polyfold `|∫D|`. -/
theorem polyfold_pullBundle : (pullBundle E H hc hΨ hZ hE hF).polyfold = c.polyfold.polyfoldClass (c.isZhou hZ) := polyfold_bundleClass _ _ _ _ _

end Bundle

/-! ## 6. The section -/

section Section

/-- **A property of the bundle and of the section in a chart passes to the charts of `∫D`**: the strong bundle over `Ψ_d` and the section are those over `Ψ`. -/
theorem Choice.forall_pullCharts {E : ∀ i, BundleChartOver μ (Ψ i).1} (σ : ∀ α : C.Obj, μ.V α)
    (p : ∀ (O : Type 1) [TopologicalSpace O] [T2Space O] [ParacompactSpace O] (P : MPolyfold O) (K : Type 1) [TopologicalSpace K] [T2Space K] [ParacompactSpace K] (q : K → O)
      [∀ x, AddCommGroup (q ⁻¹' {x})] [∀ x, Module ℝ (q ⁻¹' {x})] (_ : StrongBundle P q) (_ : O → K), Prop) (k : c.PIdx Ψ)
    (h : p (Ψ (c.ix k)).1.O (Ψ (c.ix k)).1.P (E (c.ix k)).K (E (c.ix k)).p (E (c.ix k)).B ((E (c.ix k)).secOf σ)) :
    p (c.pUnif Ψ k).1.O (c.pUnif Ψ k).1.P (c.pullCharts E k).K (c.pullCharts E k).p (c.pullCharts E k).B ((c.pullCharts E k).secOf fun e => σ e.1) := by
  have h1 : ∀ (Ψ₀ : S.Unif) (h₀ : Ψ₀ = Ψ (c.ix k)), p Ψ₀.1.O Ψ₀.1.P (castChart (E (c.ix k)) Ψ₀ h₀).K (castChart (E (c.ix k)) Ψ₀ h₀).p (castChart (E (c.ix k)) Ψ₀ h₀).B
      ((castChart (E (c.ix k)) Ψ₀ h₀).secOf σ) := by rintro _ rfl; exact h
  have h2 : ∀ (i : L.Idx) (E₀ : BundleChartOver μ i.1.1) (_ : p i.1.1.O i.1.1.P E₀.K E₀.p E₀.B (E₀.secOf σ)) (Φ : (L.total hcov).LocalUniformizer) (h₀ : Φ = L.sheet hcov i.1 i.2),
      p Φ.O Φ.P (sheetChartOf i E₀ Φ h₀).K (sheetChartOf i E₀ Φ h₀).p (sheetChartOf i E₀ Φ h₀).B ((sheetChartOf i E₀ Φ h₀).secOf fun e => σ e.1) := by
    rintro i E₀ h₁ _ rfl; exact h₁
  exact h2 _ _ (h1 _ _) _ _

variable {c} (E : ∀ i, BundleChartOver μ (Ψ i).1) (H : HasBundleTransitions E) (hc : c.Prefers Ψ) (hΨ : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))
  {σ : ∀ α : C.Obj, μ.V α} (hσ : ∀ φ : C.Mor, μ.map φ (σ (C.toGroupoidStr.src φ)) = σ (C.toGroupoidStr.tgt φ)) (hs : ∀ i, (E i).B.IsScSmoothSection ((E i).secOf σ))

variable {E} in
include hs in
/-- **The section `(α, d) ↦ σ(α)` is sc-smooth in the charts of `∫D`.** -/
theorem isScSmoothSection_pull (k : c.PIdx Ψ) : (c.pullCharts E k).B.IsScSmoothSection ((c.pullCharts E k).secOf fun e => σ e.1) :=
  c.forall_pullCharts σ (fun _ _ _ _ _ _ _ _ _ _ _ _ B s => B.IsScSmoothSection s) k (hs _)

/-- The section `[α] ↦ [(α, σ(α))]` of `|E_μ| → |C|`. -/
abbrev baseSection : StrongPolyfoldBundle.ScSection (bundleClass E H.isBundleTrans hΨ hZ hE hF) :=
  naturalSection E H.isBundleTrans hΨ hZ hE hF hσ hs fun i q => (E i).obj_secOf σ q

/-- **The section `[(α, d)] ↦ [((α, d), σ(α))]`** of the strong polyfold bundle over `|∫D|`. It is sc-smooth. -/
def pullSection : StrongPolyfoldBundle.ScSection (pullBundle E H hc hΨ hZ hE hF) :=
  naturalSection (S := c.polyfold) (Ψ := c.pUnif Ψ) (c.pullCharts E) (hasBundleTransitions_pull c H).isBundleTrans (isCovering_pull hc hΨ) (c.isZhou hZ) (c.isEffective hE) (mem_F_pull c hF)
    (σ := fun e => σ e.1) (natural_pull (L.totalProj hcov) μ hσ) (isScSmoothSection_pull hs) fun k q => (c.pullCharts E k).obj_secOf (fun e => σ e.1) q

theorem pullSection_apply (e : D.EObj) : (pullSection E H hc hΨ hZ hE hF hσ hs).toFun (D.groupoid.π e) = (L.pullF hcov μ).groupoid.π ((L.pullF hcov μ).objMk e (σ e.1)) :=
  naturalSection_apply (S := c.polyfold) (Ψ := c.pUnif Ψ) _ _ _ _ _ _ _ _ e

/-- **The class of `(α, d)` is a zero of the section if and only if `σ(α) = 0`.** -/
theorem mem_solutionSet_pullSection (e : D.EObj) : D.groupoid.π e ∈ (pullSection E H hc hΨ hZ hE hF hσ hs).solutionSet ↔ σ e.1 = 0 :=
  mem_solutionSet_naturalSection (S := c.polyfold) (Ψ := c.pUnif Ψ) _ _ _ _ _ _ _ _ e

/-- **The zero set over `|∫D|` is the preimage of the zero set over `|C|`.** -/
theorem solutionSet_pullSection : (pullSection E H hc hΨ hZ hE hF hσ hs).solutionSet = (L.totalProj hcov).orbitMap ⁻¹' (baseSection E H hΨ hZ hE hF hσ hs).solutionSet := by
  ext z
  induction z using Quotient.inductionOn with | h e => ?_
  exact (mem_solutionSet_pullSection E H hc hΨ hZ hE hF hσ hs e).trans (mem_solutionSet_naturalSection H.isBundleTrans hΨ hZ hE hF hσ hs (fun i q => (E i).obj_secOf σ q) e.1).symm

end Section

/-- **The zeros over a compact part of the zero set form a compact set.** So the preimage of a compact component of the zero set of `[α] ↦ [(α, σ(α))]` is a compact subset of the zero set over `|∫D|`. -/
theorem isCompact_preimage_solutions {c : L.Choice hcov} (E : ∀ i, BundleChartOver μ (Ψ i).1) (H : HasBundleTransitions E) (hc : c.Prefers Ψ) (hΨ : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective)
    (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q)) {σ : ∀ α : C.Obj, μ.V α} (hσ : ∀ φ : C.Mor, μ.map φ (σ (C.toGroupoidStr.src φ)) = σ (C.toGroupoidStr.tgt φ))
    (hs : ∀ i, (E i).B.IsScSmoothSection ((E i).secOf σ)) {K : Set C.toGroupoidStr.OrbitSpace} (hK : IsCompact ((baseSection E H hΨ hZ hE hF hσ hs).solutionSet ∩ K)) :
    IsCompact ((pullSection E H hc hΨ hZ hE hF hσ hs).solutionSet ∩ (L.totalProj hcov).orbitMap ⁻¹' K) := by
  rw [solutionSet_pullSection]
  exact L.isCompact_preimage_totalProj hcov hK

end LocalSystem

end SFT
