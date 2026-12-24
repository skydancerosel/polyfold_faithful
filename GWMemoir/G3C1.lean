import GWMemoir.G3B0
import GWMemoir.G2F2
import Polyfold.Chapter13.ScPlusSectionOn

/-!
# The multisection of a family of branches

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 13.2.1, over
the model `g2fMX hH` of a family of uniformizers with bundle data and a cocycle `T`.

For `b : G3Br T k`, `k > 0`, the weight of a point `w` of the total space over the point `q` of the
chart `i` is `#{l | w = value l at q} / k`: coincident values are counted with multiplicity.

* `scPlusOn_smul`: a local sc⁺-section multiplied by an sc-smooth function.
* `G3Fn Φ`: the sc-smooth functions on the charts invariant under all transitions; `G3Fn.const`,
  `G3Fn.mul`.
* **`G3Br.smul`**: the family of branches `β · b`; `G3Br.zero`: the family with values `0`.
* `g3cLam hH b`: the weight function; `g3cLam_mk`: its value at `lift_q(v)`.
* **`isWFunctor_g3cLam`**, **`isLocalRepOn_g3cLam`**, `exists_isLocalRepOn_g3cLam`,
  **`isScPlusMultisection_g3cLam`**.
* `G3Br.smul_local`: the local sections of `β · b` are `β s_l`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.StrongBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Polyfold.StrongBundle.LocalIso Polyfold.EpStrongBundle Polyfold.SBLocalization

/-! ## 1. Local sc⁺-sections times functions -/

section Smul

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **The product of an sc-smooth function and a local sc⁺-section** on an open set `V`. -/
theorem scPlusOn_smul {V : Set X} (hV : IsOpen V) {s : X → Y} (hs : B.IsScPlusSectionOn s V)
    (hsec : IsSection P s) {f : X → ℝ} (hf : PX.IsScSmoothMap realPolyfold f) :
    B.IsScPlusSectionOn (sectionSmul P f s) V := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨-, G, -, hGs⟩ := hs
    exact ⟨fun y hy => hy.elim, G, fun y hy => hy.elim, hGs⟩
  have : Nonempty V := hne.to_subtype
  have := PX.paracompactSpace_subtype V
  have := paracompactSpace_pullbackSpace (f := (Subtype.val : V → X)) (PX.restrictOpen hV) B
  have h1 := (hs.restrictOpen hV hsec).smul_left
    (hf.comp (MPolyfold.isScSmoothMap_subtypeVal hV))
  have h2 := (B.restrictIso hV).isScPlusSectionOn_transport (h1.isScPlusSectionOn isOpen_univ)
    isOpen_univ subset_rfl
  rw [preimage_univ, inter_univ] at h2
  obtain ⟨-, G, hG, hGs⟩ := h2
  refine ⟨fun y _ => hsec.sectionSmul y, G, fun y hy => (hG y hy).trans ?_, hGs⟩
  have hr := isSection_restrictSection (V := V) hsec
  change (B.restrictIso hV).Φ (sectionSmul _ _ _ ((B.restrictIso hV).g y)) = _
  rw [B.restrictIso_g_of_mem hV hy, sectionSmul_apply hr, sectionSmul_apply hsec]
  exact congrArg Subtype.val (((B.restrictIso hV).fiber_linear ⟨y, hy⟩ y (mem_univ _) rfl).map_smul
    (f y) ⟨_, hr ⟨y, hy⟩⟩)

end Smul

/-! ## 2. Operations on families of branches -/

section Br

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}

variable (Φ) in
/-- **An invariant sc-smooth function on the charts.** -/
structure G3Fn where
  /-- The function on the chart `i`. -/
  toFun : ∀ i, (Φ i).O → ℝ
  /-- Every transition preserves it. -/
  inv : ∀ i j (h : (Φ i).Trans (Φ j)), toFun i h.src = toFun j h.tgt
  /-- It is sc-smooth on every chart. -/
  smooth : ∀ i, (Φ i).P.IsScSmoothMap realPolyfold (toFun i)

/-- The constant function `t`. -/
def G3Fn.const (t : ℝ) : G3Fn Φ :=
  ⟨fun _ _ => t, fun _ _ _ => rfl, fun _ => isScSmoothMap_real_const t⟩

/-- The product. -/
def G3Fn.mul (β γ : G3Fn Φ) : G3Fn Φ :=
  ⟨fun i q => β.toFun i q * γ.toFun i q, fun i j h => by rw [β.inv i j h, γ.inv i j h],
    fun i => (β.smooth i).real_mul (γ.smooth i)⟩

variable {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D} {k : ℕ}

theorem g3c_lift_injective {Ψ : C.Uniformizer} {F₀ : Type 1} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] [CompleteSpace F₀] (D₀ : GwIsoBunData Ψ F₀) (q : Ψ.O) :
    Injective (D₀.lift q) := fun _ _ h => (D₀.fiber q).symm.injective (Subtype.ext h)

theorem g3c_lift_fiber {Ψ : C.Uniformizer} {F₀ : Type 1} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] [CompleteSpace F₀] (D₀ : GwIsoBunData Ψ F₀) {q : Ψ.O} (y : D₀.K)
    (h : D₀.p y = q) : D₀.lift q (D₀.fiber q ⟨y, h⟩) = y :=
  congrArg Subtype.val ((D₀.fiber q).symm_apply_apply ⟨y, h⟩)

/-- A multiple of the section in the coordinates of the fibre. -/
theorem g3c_sectionSmul {Ψ : C.Uniformizer} {F₀ : Type 1} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] [CompleteSpace F₀] (D₀ : GwIsoBunData Ψ F₀) {s : Ψ.O → D₀.K}
    (hs : IsSection D₀.p s) (f : Ψ.O → ℝ) {q : Ψ.O} {v : D₀.rep.L q} (h : s q = D₀.lift q v) :
    sectionSmul D₀.p f s q = D₀.lift q (f q • v) := by
  rw [sectionSmul_apply hs]
  have e : (⟨s q, hs q⟩ : D₀.p ⁻¹' {q}) = (D₀.fiber q).symm v := Subtype.ext h
  rw [e, ← map_smul]
  rfl

/-- The local sections `β s_l`: `s_l`, extended by `0` off `V`, times `β`. -/
def g3cSmulSec (β : G3Fn Φ) (i : κ) (V : Set (Φ i).O) (s : Fin k → (Φ i).O → (D i).K) :
    Fin k → (Φ i).O → (D i).K :=
  fun l => sectionSmul (D i).p (β.toFun i) (extendByZero (D i).p (s l) V)

theorem g3cSmulSec_scPlus (β : G3Fn Φ) (i : κ) {V : Set (Φ i).O} (hV : IsOpen V)
    {s : Fin k → (Φ i).O → (D i).K} (hs : ∀ l, (D i).B.IsScPlusSectionOn (s l) V) (l : Fin k) :
    (D i).B.IsScPlusSectionOn (g3cSmulSec β i V s l) V :=
  scPlusOn_smul hV (hs l).extendByZero (isSection_extendByZero (hs l).1) (β.smooth i)

theorem g3cSmulSec_apply (β : G3Fn Φ) (i : κ) {V : Set (Φ i).O}
    {s : Fin k → (Φ i).O → (D i).K} (hs : ∀ l, (D i).B.IsScPlusSectionOn (s l) V) (l : Fin k)
    {q : (Φ i).O} (hq : q ∈ V) {v : (D i).rep.L q} (h : s l q = (D i).lift q v) :
    g3cSmulSec β i V s l q = (D i).lift q (β.toFun i q • v) :=
  g3c_sectionSmul (D i) (isSection_extendByZero (hs l).1) _ ((extendByZero_of_mem hq).trans h)

/-- **The local sections of `β · b` are `β s_l`**: if near `q₀` the values of `b` are those of the
sc⁺-sections `s_l`, those of `β · b` are the values of the sc⁺-sections `β s_l`. -/
theorem G3Br.smul_local (b : G3Br T k) (β : G3Fn Φ) (i : κ) {V : Set (Φ i).O}
    {s : Fin k → (Φ i).O → (D i).K} (hs : ∀ l, (D i).B.IsScPlusSectionOn (s l) V)
    (hπ : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i).lift q (b.val i q (π l))) :
    ∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l,
      g3cSmulSec β i V s l q = (D i).lift q (β.toFun i q • b.val i q (π l)) := fun q hq => by
  obtain ⟨π, h⟩ := hπ q hq
  exact ⟨π, fun l => g3cSmulSec_apply β i hs l hq (h l)⟩

/-- **The family of branches `β · b`.** -/
def G3Br.smul (β : G3Fn Φ) (b : G3Br T k) : G3Br T k where
  val i q l := β.toFun i q • b.val i q l
  equiv i j h := by
    obtain ⟨π, hπ⟩ := b.equiv i j h
    exact ⟨π, fun l => by rw [map_smul, hπ, β.inv i j h]⟩
  smooth i q₀ := by
    obtain ⟨V, s, hV, hq, hs, hπ⟩ := b.smooth i q₀
    exact ⟨V, g3cSmulSec β i V s, hV, hq, g3cSmulSec_scPlus β i hV hs, b.smul_local β i hs hπ⟩

@[simp] theorem G3Br.smul_val (β : G3Fn Φ) (b : G3Br T k) (i : κ) (q : (Φ i).O) (l : Fin k) :
    (b.smul β).val i q l = β.toFun i q • b.val i q l := rfl

/-- The family of `k` branches with values `0`. -/
def G3Br.zero (T : G2cCocycle D) (k : ℕ) : G3Br T k where
  val _ _ _ := 0
  equiv _ _ _ := ⟨1, fun _ => map_zero _⟩
  smooth i _ := ⟨univ, fun _ => fiberZero (D i).p, isOpen_univ, mem_univ _, fun _ =>
    (StrongBundle.isScPlusSection_fiberZero (B := (D i).B)).isScPlusSectionOn isOpen_univ,
    fun q _ => ⟨1, fun _ => congrArg Subtype.val (map_zero ((D i).fiber q).symm).symm⟩⟩

end Br

/-! ## 3. The weight function -/

section Lam

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T) {k : ℕ} (b : G3Br T k)

local notation "MM" => g2fMX hH

open Classical in
/-- The number of the values of `b` at `q` equal to `v`, with multiplicity. -/
def g3cCount (i : κ) (q : (Φ i).O) (v : (D i).rep.L q) : ℕ :=
  (Finset.univ.filter fun l => v = b.val i q l).card

open Classical in
/-- **The weight function `Λ_b`**: `Λ_b(w) = #{l | w = value l at P(w)} / k`. -/
def g3cLam (w : (MM).W) : ℚ≥0 :=
  ((Finset.univ.filter fun l => w.2 = (D w.1.down.1).lift ((D w.1.down.1).p w.2)
    (b.val w.1.down.1 ((D w.1.down.1).p w.2) l)).card : ℚ≥0) / k

/-- **`Λ_b` at the point `lift_q(v)`.** -/
theorem g3cLam_mk (i : ULift.{1} (G2cIx Φ)) (q : (Φ i.down.1).O) (v : (D i.down.1).rep.L q) :
    g3cLam hH b (⟨i, (D i.down.1).lift q v⟩ : (MM).W) = (g3cCount b i.down.1 q v : ℚ≥0) / k := by
  classical
  have key : ∀ q', q' = q → ∀ l, ((D i.down.1).lift q v = (D i.down.1).lift q'
      (b.val i.down.1 q' l) ↔ v = b.val i.down.1 q l) := by
    rintro _ rfl l
    exact (g3c_lift_injective (D i.down.1) _).eq_iff
  unfold g3cLam g3cCount
  congr 3
  exact Finset.filter_congr fun l _ => key _ ((D i.down.1).p_lift q v) l

/-- The cocycle preserves the count. -/
theorem g3cCount_T (i j : κ) (a : (Φ i).Trans (Φ j)) (v : (D i).rep.L a.src) :
    g3cCount b j a.tgt (T.T i j a v) = g3cCount b i a.src v := by
  classical
  obtain ⟨π, hπ⟩ := b.equiv i j a
  unfold g3cCount
  refine (Finset.card_bij (fun l _ => π l) (fun l hl => ?_) (fun _ _ _ _ h => π.injective h)
    fun l hl => ?_).symm
  · rw [Finset.mem_filter] at hl ⊢
    exact ⟨Finset.mem_univ _, by rw [← hπ, ← hl.2]⟩
  · rw [Finset.mem_filter] at hl
    refine ⟨π.symm l, ?_, π.apply_symm_apply l⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (T.TE a).injective ?_⟩
    change T.T i j a v = T.T i j a (b.val i a.src (π.symm l))
    rw [hπ, π.apply_symm_apply]
    exact hl.2

/-- **`Λ_b` is a functor** (Definition 13.2.1). -/
theorem isWFunctor_g3cLam : IsWFunctor (MM) (g3cLam hH b) := by
  rintro ⟨⟨⟨⟨i, j⟩, a⟩, ⟨i', y⟩⟩, hq⟩
  obtain rfl : i' = i := congrArg Sigma.fst hq
  have hya : (D i'.down.1).p y = a.src := eq_of_heq (Sigma.mk.inj hq).2
  have h := g2f_transAct hH _ _ hq i' j a rfl y rfl hya
  have hy : (⟨i', y⟩ : (MM).W) = ⟨i', (D i'.down.1).lift a.src
      ((D i'.down.1).fiber _ ⟨y, hya⟩)⟩ :=
    congrArg (Sigma.mk i') (g3c_lift_fiber _ y hya).symm
  exact (congrArg (g3cLam hH b) h).trans ((g3cLam_mk hH b j a.tgt _).trans
    ((congrArg (fun n : ℕ => (n : ℚ≥0) / k) (g3cCount_T b _ _ a _)).trans
      ((g3cLam_mk hH b i' a.src _).symm.trans (congrArg (g3cLam hH b) hy.symm))))

/-- The section of the model over the chart `i` given by the section `s` of `K_i → O_i`. -/
def g3cBr (i : G2cIx Φ) (s : (Φ i.1).O → (D i.1).K) : (MM).Obj → (MM).W :=
  (g2fSg hH i).Φ ∘ s ∘ (g2fSg hH i).g

theorem g3cBr_mk (i : G2cIx Φ) (s : (Φ i.1).O → (D i.1).K) (q : (Φ i.1).O) :
    g3cBr hH i s ⟨ULift.up i, q⟩ = ⟨ULift.up i, s q⟩ := by
  have h : (g2fSg hH i).g ((g2fSg hH i).ϕ q) = q := (g2fSg hH i).base.left_inv q (mem_univ _)
  change (g2fSg hH i).Φ (s ((g2fSg hH i).g ((g2fSg hH i).ϕ q))) = _
  rw [h]
  rfl

theorem g3cBr_scPlus (i : G2cIx Φ) {s : (Φ i.1).O → (D i.1).K} {V : Set (Φ i.1).O}
    (hV : IsOpen V) (hs : (D i.1).B.IsScPlusSectionOn s V) :
    SBLocalization.IsScPlusSectionOn (MM) (g3cBr hH i s) (Sigma.mk (ULift.up i) '' V) := by
  have h := (g2fSg hH i).isScPlusSectionOn_transport hs hV (subset_univ _)
  have e : range (Sigma.mk (β := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).O) (ULift.up i)) ∩
      (g2fSg hH i).g ⁻¹' V = Sigma.mk (ULift.up i) '' V := by
    ext x
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      have h : (g2fSg hH i).g ((g2fSg hH i).ϕ q) = q :=
        (g2fSg hH i).base.left_inv q (mem_univ _)
      exact ⟨q, h ▸ hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have h : (g2fSg hH i).g ((g2fSg hH i).ϕ q) = q :=
        (g2fSg hH i).base.left_inv q (mem_univ _)
      exact ⟨⟨q, rfl⟩, show (g2fSg hH i).g ((g2fSg hH i).ϕ q) ∈ V from h.symm ▸ hq⟩
  exact StrongBundle.IsScPlusSectionOn.mono h (isOpenMap_sigmaMk _ hV) e.ge

variable (hk : 0 < k)

include hk in
/-- **The local representation of `Λ_b`** over `V ⊆ O_i`: if the values of `b` on `V` are those of
the sc⁺-sections `s_1, …, s_k`, these represent `Λ_b` with the weights `1/k`. -/
theorem isLocalRepOn_g3cLam (i : G2cIx Φ) {V : Set (Φ i.1).O} (hV : IsOpen V)
    {s : Fin k → (Φ i.1).O → (D i.1).K} (hs : ∀ l, (D i.1).B.IsScPlusSectionOn (s l) V)
    (hπ : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i.1).lift q (b.val i.1 q (π l))) :
    IsLocalRepOn (MM) (g3cLam hH b) (Sigma.mk (ULift.up i) '' V) (fun l => g3cBr hH i (s l))
      fun _ => (1 / k : ℚ≥0) := by
  classical
  have hk' : (k : ℚ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun _ => by positivity, fun l => g3cBr_scPlus hH i hV (hs l), ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hk']
  rintro ⟨i', y⟩ ⟨q, hq, hw⟩
  obtain rfl : ULift.up i = i' := congrArg Sigma.fst hw
  have hy : q = (D i.1).p y := eq_of_heq (Sigma.mk.inj hw).2
  subst hy
  set q := (D i.1).p y with hqd
  set v := (D i.1).fiber q ⟨y, rfl⟩ with hv
  have hyv : y = (D i.1).lift q v := (g3c_lift_fiber _ y rfl).symm
  obtain ⟨π, h⟩ := hπ q hq
  have h1 : g3cLam hH b (⟨ULift.up i, y⟩ : (MM).W) = (g3cCount b i.1 q v : ℚ≥0) / k :=
    (congrArg (fun z => g3cLam hH b (⟨ULift.up i, z⟩ : (MM).W)) hyv).trans
      (g3cLam_mk hH b (ULift.up i) q v)
  have h2 : ∀ l, ((⟨ULift.up i, y⟩ : (MM).W) = g3cBr hH i (s l) ((MM).P ⟨ULift.up i, y⟩) ↔
      v = b.val i.1 q (π l)) := fun l => by
    have e : g3cBr hH i (s l) ((MM).P ⟨ULift.up i, y⟩) = ⟨ULift.up i, s l q⟩ :=
      g3cBr_mk hH i (s l) q
    rw [e, h l]
    constructor
    · intro h3
      have h4 : y = (D i.1).lift q (b.val i.1 q (π l)) := eq_of_heq (Sigma.mk.inj h3).2
      exact g3c_lift_injective _ _ (hyv.symm.trans h4)
    · intro h3
      exact congrArg (Sigma.mk (ULift.up i)) (hyv.trans (congrArg _ h3))
  rw [h1]
  have h5 : (∑ l, if (⟨ULift.up i, y⟩ : (MM).W) = g3cBr hH i (s l) ((MM).P ⟨ULift.up i, y⟩)
      then (1 / k : ℚ≥0) else 0) = ∑ l, if v = b.val i.1 q l then (1 / k : ℚ≥0) else 0 := by
    rw [← Equiv.sum_comp π fun l => if v = b.val i.1 q l then (1 / k : ℚ≥0) else 0]
    exact Finset.sum_congr rfl fun l _ => if_congr (h2 l) rfl rfl
  refine Eq.trans ?_ h5.symm
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rfl

include hk in
/-- **Local representations of `Λ_b` at every point**, by `k` sections of weight `1/k`. -/
theorem exists_isLocalRepOn_g3cLam (i : G2cIx Φ) (q₀ : (Φ i.1).O) :
    ∃ (V : Set (Φ i.1).O) (s : Fin k → (Φ i.1).O → (D i.1).K), IsOpen V ∧ q₀ ∈ V ∧
      (∀ l, (D i.1).B.IsScPlusSectionOn (s l) V) ∧
      (∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i.1).lift q (b.val i.1 q (π l))) ∧
      IsOpen (Sigma.mk (β := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).O) (ULift.up i) '' V) ∧
      IsLocalRepOn (MM) (g3cLam hH b) (Sigma.mk (ULift.up i) '' V) (fun l => g3cBr hH i (s l))
        fun _ => (1 / k : ℚ≥0) := by
  obtain ⟨V, s, hV, hq, hs, hπ⟩ := b.smooth i.1 q₀
  exact ⟨V, s, hV, hq, hs, hπ, isOpenMap_sigmaMk _ hV, isLocalRepOn_g3cLam hH b hk i hV hs hπ⟩

include hk in
/-- **`Λ_b` is an sc⁺-multisection** (Definition 13.2.1). -/
theorem isScPlusMultisection_g3cLam : IsScPlusMultisection (MM) (g3cLam hH b) := by
  refine ⟨isWFunctor_g3cLam hH b, ?_⟩
  rintro ⟨⟨i⟩, q₀⟩
  obtain ⟨V, s, -, hq, -, -, hO, h⟩ := exists_isLocalRepOn_g3cLam hH b hk i q₀
  exact hasLocalSectionStructure_of_isLocalRepOn hO ⟨q₀, hq, rfl⟩ h

/-- `Λ_b(w)` is positive exactly at the values of `b`. -/
theorem g3cLam_pos_iff (i : ULift.{1} (G2cIx Φ)) (q : (Φ i.down.1).O)
    (v : (D i.down.1).rep.L q) :
    0 < g3cLam hH b (⟨i, (D i.down.1).lift q v⟩ : (MM).W) ↔ ∃ l, v = b.val i.down.1 q l := by
  classical
  rw [g3cLam_mk]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : g3cCount b i.down.1 q v = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l _ => hn l)
    rw [this] at h
    simp at h
  · rintro ⟨l, hl⟩
    have h1 : 0 < g3cCount b i.down.1 q v :=
      Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
    have h2 : 0 < k := l.pos
    have h3 : (0 : ℚ≥0) < g3cCount b i.down.1 q v := by exact_mod_cast h1
    have h4 : (0 : ℚ≥0) < k := by exact_mod_cast h2
    exact div_pos h3 h4

end Lam

end GWMemoir
