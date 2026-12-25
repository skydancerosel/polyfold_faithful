import SFT.Building.CoreSmoothOperations
import SFT.Building.MovedFunction

/-!
# The core-smooth families of transitions between the charts at buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13,
Proposition 3.12; blueprint for the stable buildings, 12.5.

* `exists_ambient_comp`, `exists_ambient_of_isScSmoothOn`: sc-smooth maps between the parameter sets `O`, as restrictions of sc-smooth maps on relatively open sets of the points with `r_m ≥ 0`.
* `hasTransition_self`: the families of 12.1 (`HasTransition`) exist within one full chart.
* `isSmoothGerm_hat`, `IsSmoothGerm.transl`, **`IsSmoothGerm.comp`**, **`IsSmoothGerm.inv`**: the closure properties of the regularity `IsSmoothGerm`.
* **`buildingCS`**: the class CS of core-smooth families for the uniformizer construction `buildingUniformizers δ 𝒞`. A uniformizer determines the chart (`uniformizer_injective`), so that there is
  no choice of a representation; `buildingCS_iff`.
* **`csClosed_buildings`**: the class contains the families `q ↦ (g, q)`, and is stable under translations by the groups, inversion and composition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface
open GroupoidStr (TransitionSet)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X X' X'' : ChartData δ}

/-! ## 1. Sc-smooth maps on the points with `r_m ≥ 0` -/

variable (X) in
/-- The points with `r_m ≥ 0`. -/
abbrev quad : Set (X.Sp 0) := {p | ∀ m, 0 ≤ p.1.1 m}

theorem isScDomain_quad {N : Set (X.Sp 0)} (hN : IsOpen N) : IsScDomain X.Sp (N ∩ X.quad) :=
  (show IsRelOpenInQuadrant X.Sp X.quad (N ∩ X.quad) from ⟨X.retr.relOpen.isPartialQuadrant, N, hN, rfl⟩).isScDomain

theorem mem_quad {p : X.Sp 0} (hp : p ∈ X.O) : p ∈ X.quad := r_nonneg hp

variable (X) in
theorem isInducing_val : IsInducing fun x : X.Space => x.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing

theorem continuousAt_of_quad {F : Type*} [TopologicalSpace F] {N : Set (X.Sp 0)} (hN : IsOpen N) {f : X.Sp 0 → F} (hf : ContinuousOn f (N ∩ X.quad)) {x : X.Space} (hx : x.down.1 ∈ N) :
    ContinuousAt (fun x : X.Space => f x.down.1) x := by
  have h1 : Tendsto (fun x : X.Space => x.down.1) (𝓝 x) (𝓝[N ∩ X.quad] x.down.1) :=
    tendsto_nhdsWithin_iff.2 ⟨(X.isInducing_val).continuous.continuousAt, ((X.isInducing_val).continuous.continuousAt.eventually (hN.mem_nhds hx)).mono fun y hy => ⟨hy, mem_quad y.down.2⟩⟩
  exact (hf _ ⟨hx, mem_quad x.down.2⟩).tendsto.comp h1

/-- **Compositions through `O'`**: let `f` be sc-smooth near `p₀ ∈ O` and map the points of `O` to `O'`, and let `g` be sc-smooth near `f(p₀)`. Then `g ∘ f` is on `O` the restriction of an sc-smooth
map. The map is `g ∘ f ∘ R` with the retraction `R` of the chart. -/
theorem exists_ambient_comp {F : ScBanach} {f : X.Sp 0 → X'.Sp 0} {g : X'.Sp 0 → F 0} {N A : Set (X.Sp 0)} {N' : Set (X'.Sp 0)} (hN : IsOpen N) (hN' : IsOpen N') (hA : IsOpen A)
    (hf : IsScSmooth (N ∩ X.quad) f) (hg : IsScSmooth (N' ∩ X'.quad) g) {p₀ : X.Sp 0} (h0 : p₀ ∈ X.O) (hpN : p₀ ∈ N) (hpA : p₀ ∈ A) (hpN' : f p₀ ∈ N')
    (hfO : ∀ p ∈ X.O, p ∈ N → p ∈ A → f p ∈ X'.O) :
    ∃ M : Set (X.Sp 0), IsOpen M ∧ p₀ ∈ M ∧ (∀ p ∈ X.O, p ∈ M → p ∈ N ∧ p ∈ A ∧ f p ∈ N') ∧ ∃ G : X.Sp 0 → F 0, IsScSmooth (M ∩ X.quad) G ∧ ∀ p ∈ X.O, p ∈ M → G p = g (f p) := by
  let R := X.retr
  have hRO : ∀ p ∈ X.O, R p = p := fun p hp => R.apply_eq_self_of_mem_retract hp
  have hOU : X.O ⊆ R.U := R.retract_subset
  obtain ⟨O₁, hO₁, hU⟩ := R.relOpen.relOpen
  have hcR := continuousOn_of_isScSmooth R.isScSmooth
  obtain ⟨G₁, hG₁, e₁⟩ := continuousOn_iff'.1 hcR (N ∩ A) (hN.inter hA)
  have hR1 : ∀ p ∈ R.U, p ∈ G₁ → R p ∈ N ∩ A := fun p hp hp' => (e₁.symm.subset ⟨hp', hp⟩).1
  have hR2 : MapsTo R (R.U ∩ G₁) (N ∩ X.quad) := fun p hp => ⟨(hR1 p hp.1 hp.2).1, mem_quad (R.apply_mem_retract hp.1)⟩
  have hcf : ContinuousOn (f ∘ R) (R.U ∩ G₁) := (continuousOn_of_isScSmooth hf).comp (hcR.mono inter_subset_left) hR2
  obtain ⟨G₂, hG₂, e₂⟩ := continuousOn_iff'.1 hcf N' hN'
  have hM : ∀ p ∈ (O₁ ∩ G₁ ∩ G₂) ∩ X.quad, p ∈ R.U ∩ G₁ ∧ f (R p) ∈ N' := fun p hp => by
    have h1 : p ∈ R.U ∩ G₁ := ⟨by rw [hU]; exact ⟨hp.1.1.1, hp.2⟩, hp.1.1.2⟩
    exact ⟨h1, (e₂.symm.subset ⟨hp.1.2, h1⟩).1⟩
  have hMo : IsOpen (O₁ ∩ G₁ ∩ G₂) := (hO₁.inter hG₁).inter hG₂
  have hd := isScDomain_quad hMo
  have a1 : p₀ ∈ O₁ := (hU.subset (hOU h0)).1
  have a2 : p₀ ∈ G₁ := (e₁.subset ⟨show R p₀ ∈ N ∩ A by rw [hRO p₀ h0]; exact ⟨hpN, hpA⟩, hOU h0⟩).1
  have a3 : p₀ ∈ G₂ := (e₂.subset ⟨show f (R p₀) ∈ N' by rw [hRO p₀ h0]; exact hpN', hOU h0, a2⟩).1
  refine ⟨O₁ ∩ G₁ ∩ G₂, hMo, ⟨⟨a1, a2⟩, a3⟩, fun p hp hpM => ?_, g ∘ (f ∘ R), ?_, fun p hp _ => congrArg (fun q => g (f q)) (hRO p hp)⟩
  · obtain ⟨h1, h2⟩ := hM p ⟨hpM, mem_quad hp⟩
    have h3 := hR1 p h1.1 h1.2
    rw [hRO p hp] at h2 h3
    exact ⟨h3.1, h3.2, h2⟩
  · refine IsScSmooth.comp hd (isScDomain_quad hN') hg (IsScSmooth.comp hd (isScDomain_quad hN) hf (R.isScSmooth.of_subset hd fun p hp => (hM p hp).1.1) fun p hp => hR2 (hM p hp).1) fun p hp => ?_
    have h1 := (hM p hp).1
    have h3 := hR1 p h1.1 h1.2
    exact ⟨(hM p hp).2, mem_quad (hfO _ (R.apply_mem_retract h1.1) h3.1 h3.2)⟩

/-- **An sc-smooth map `O ⊇ U → O'`** is near every point the restriction of an sc-smooth map on a relatively open set of the points with `r_m ≥ 0`. -/
theorem exists_ambient_of_isScSmoothOn {F : X.Space → X'.Space} {U : Set X.Space} (hF : X.polyfold.IsScSmoothOn X'.polyfold F U) {x₀ : X.Space} (hx₀ : x₀ ∈ U) :
    ∃ (N : Set (X.Sp 0)) (f : X.Sp 0 → X'.Sp 0), IsOpen N ∧ x₀.down.1 ∈ N ∧ IsScSmooth (N ∩ X.quad) f ∧ ∀ x ∈ U, x.down.1 ∈ N → (F x).down.1 = f x.down.1 := by
  have hO := X.isScRetract
  have hO' := X'.isScRetract
  obtain ⟨N₁, hN₁, hN₁U⟩ := X.isInducing_val.isOpen_iff.1 hF.isOpen
  have hm : ∀ x : X.Space, x ∈ U ↔ x.down.1 ∈ N₁ := fun x => by rw [← hN₁U]; rfl
  let R := X.retr
  have h1 := hF.smooth (saURetractChart hO ⟨_, X.center_mem⟩) (saURetractChart hO' ⟨_, X'.center_mem⟩) (X.polyfold.isChart_of_mem (mem_singleton _)) (X'.polyfold.isChart_of_mem (mem_singleton _)) U
    hF.isOpen (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => mem_univ _
  have hr : (R.restrict hN₁).retract = (saURetractChart hO ⟨_, X.center_mem⟩) '' U := by
    rw [R.restrict_retract hN₁]
    ext y
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨ULift.up ⟨y, h2⟩, (hm _).2 h3, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.down.2, (hm x).1 hx⟩
  have h2 := h1.comp_isScSmooth (R.restrict hN₁) hr
  obtain ⟨N, hN, hNU⟩ := (R.restrict hN₁).relOpen.relOpen
  have hmem : ∀ x ∈ U, x.down.1 ∈ (R.restrict hN₁).retract := fun x hx => by rw [hr]; exact ⟨x, hx, rfl⟩
  refine ⟨N, _, hN, (hNU.subset ((R.restrict hN₁).retract_subset (hmem x₀ hx₀))).1, by rw [hNU] at h2; exact h2, fun x hx _ => ?_⟩
  have e : R.restrict hN₁ x.down.1 = x.down.1 := (R.restrict hN₁).apply_eq_self_of_mem_retract (hmem x hx)
  change _ = (F ((saURetractChart hO ⟨_, X.center_mem⟩).symm (R.restrict hN₁ x.down.1))).down.1
  rw [e]
  exact congrArg (fun z => (F z).down.1) ((saURetractChart hO ⟨_, X.center_mem⟩).toPartialEquiv.left_inv (mem_univ x)).symm

theorem isScSmooth_pair {G : ScBanach} {U : Set (G 0)} (hU : IsScDomain G U) {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [FiniteDimensional ℝ P'] {f : G 0 → P} {f' : G 0 → P'} (hf : IsScSmooth (F := ScBanach.const P) U f) (hf' : IsScSmooth (F := ScBanach.const P') U f') :
    IsScSmooth (F := ScBanach.const (P × P')) U fun x => (f x, f' x) :=
  IsScSmooth.comp hU (isScDomain_univ _) ((constProdOp P P').isScSmooth (isScDomain_univ _)) (IsScSmooth.scPair hU hf hf') (mapsTo_univ _ _)

/-! ## 2. The isomorphisms of composites and inverses -/

theorem morIso_comp {φ ψ : (buildings δ).Mor} {x y z : (buildings δ).Obj} (hs : (buildings δ).toGroupoidStr.src ψ = x) (ht : (buildings δ).toGroupoidStr.tgt ψ = y)
    (hs' : (buildings δ).toGroupoidStr.src φ = y) (ht' : (buildings δ).toGroupoidStr.tgt φ = z) (hs'' : (buildings δ).toGroupoidStr.src ((buildings δ).toGroupoidStr.comp φ ψ) = x)
    (ht'' : (buildings δ).toGroupoidStr.tgt ((buildings δ).toGroupoidStr.comp φ ψ) = z) :
    morIso hs'' ht'' = (morIso hs ht).trans (morIso hs' ht') := by
  obtain ⟨⟨γ, γ', f⟩, m, m'⟩ := ψ
  obtain ⟨⟨γ₁, γ₂, g⟩, m₁, m₂⟩ := φ
  subst hs; subst ht; subst ht'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs'
  have key : ∀ (χ : (buildings δ).Mor) (_ : χ = (⟨γ, γ₂, f.trans g⟩, m, m₂)) (h1 : (buildings δ).toGroupoidStr.src χ = (γ, m)) (h2 : (buildings δ).toGroupoidStr.tgt χ = (γ₂, m₂)),
      morIso h1 h2 = f.trans g := by rintro _ rfl h1 h2; rfl
  exact key _ (BldMor.comp_mk g f m m₁ m₁ m₂) hs'' ht''

theorem morIso_inv {φ : (buildings δ).Mor} {x y : (buildings δ).Obj} (hs : (buildings δ).toGroupoidStr.src φ = x) (ht : (buildings δ).toGroupoidStr.tgt φ = y)
    (hs' : (buildings δ).toGroupoidStr.src ((buildings δ).toGroupoidStr.inv φ) = y) (ht' : (buildings δ).toGroupoidStr.tgt ((buildings δ).toGroupoidStr.inv φ) = x) :
    morIso hs' ht' = (morIso hs ht).symm := by
  subst hs; subst ht; rfl

variable {hX : X.IsFull} {hX' : X'.IsFull} {hX'' : X''.IsFull}

theorem trIso_inv (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) : trIso (hX := hX') (hX' := hX) b.inv = (trIso b).symm := morIso_inv b.src_mor b.tgt_mor b.inv.src_mor b.inv.tgt_mor

/-- The composite, by representatives. -/
theorem trRel_comp (b' : (X'.uniformizer hX').Trans (X''.uniformizer hX'')) (b : (X.uniformizer hX).Trans (X'.uniformizer hX'))
    (hc : (buildings δ).toGroupoidStr.src b'.mor = (buildings δ).toGroupoidStr.tgt b.mor) (h : b'.src = b.tgt) {y y' y''} (h1 : trRel b y y') (h2 : trRel b' y' y'') :
    trRel (hX := hX) (hX' := hX'') (TransitionSet.comp b' b hc) y y'' := by
  obtain ⟨q, φ, q', hs, ht⟩ := b
  obtain ⟨q₁, φ', q'', hs', ht'⟩ := b'
  obtain rfl : q₁ = q' := h
  have e : trIso (hX := hX) (hX' := hX'') (TransitionSet.comp ⟨q₁, φ', q'', hs', ht'⟩ ⟨q, φ, q₁, hs, ht⟩ hc) =
      (trIso (hX := hX) (hX' := hX') ⟨q, φ, q₁, hs, ht⟩).trans (trIso (hX := hX') (hX' := hX'') ⟨q₁, φ', q'', hs', ht'⟩) := morIso_comp _ _ _ _ _ _
  refine (congrArg (fun Φ : Building.Iso _ _ => Φ.φ.φ (pr _ y)) e).trans ?_
  exact (congrArg (trIso (hX := hX') (hX' := hX'') ⟨q₁, φ', q'', hs', ht'⟩).φ.φ h1).trans h2

/-! ## 3. The closure properties -/

/-- **The group element `g` acts by a core-smooth family of isomorphisms** `Ψ(r(t)) → Ψ(g ∗ r(t))`. -/
theorem smoothFamilyAt_hat (g : X.Grp) {T : Type*} [TopologicalSpace T] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {θ : T → P} {r : T → X.Space} {t₀ : T} (hθ : ContinuousAt θ t₀)
    (ha : ∀ c, SmoothGluingAt θ (fun t => gpar (r t).down.1 c) t₀) :
    SmoothFamilyAt θ (fun t => (r t).down.1) (fun t => (g • r t).down.1) (fun t => trRel (hX := hX) (hX' := hX) ((X.uniformizer hX).hat (g, r t))) t₀ :=
  smoothFamilyAt_act g.down (hr := fun t => (r t).down.2) (hr' := fun t => (g • r t).down.2) (fun _ => rfl) hθ ha

/-- The parameters `(ã(p), v)` are sc-smooth near `O`. -/
theorem isScSmooth_famPar : IsScSmooth (E := X.Sp) (F := ScBanach.const (∀ c, (X.𝓕.S.G c).Param)) {p | p.1 ∈ glueOpen X.hB} X.𝓕.famPar :=
  isScSmooth_of_contDiffOn ((isOpen_glueOpen X.hB).preimage continuous_fst) fun m p hp => (contDiffAt_pi.2 fun c => ((X.𝓕.contDiffAt_famPar m hp c).of_le (by exact_mod_cast le_top))).contDiffWithinAt

theorem gpar_eq {p : X.Sp 0} (hp : p ∈ X.O) (c : X.I) : (gpar p c).1 = (X.𝓕.famPar p c).1 := congrArg Prod.fst (optO_val _ ((goodAt hp).param c))

/-- The gluing parameters are smooth functions of `(ã(p), v)`. -/
theorem smoothGluingAt_famPar {T : Type*} [TopologicalSpace T] {r : T → X.Sp 0} (hr : ∀ t, r t ∈ X.O) (t₀ : T) (c : X.I) : SmoothGluingAt (fun t => X.𝓕.famPar (r t)) (fun t => gpar (r t) c) t₀ :=
  ⟨fun w => (w c).1, Eventually.of_forall fun w => contDiffAt_fst.comp w (contDiffAt_pi.1 contDiffAt_id c), Eventually.of_forall fun t => gpar_eq (hr t) c⟩

variable (hX) in
/-- **The families `p ↦ (g, p)`.** -/
theorem isSmoothGerm_hat (g : X.Grp) : IsSmoothGerm hX hX (fun x => (X.uniformizer hX).hat (g, x)) univ := by
  intro x₀ _
  have hN : IsOpen {p : X.Sp 0 | p.1 ∈ glueOpen X.hB} := (isOpen_glueOpen X.hB).preimage continuous_fst
  refine ⟨_, hN, (mem_glueDom x₀.down.2).1, ⟨act g.down, (isScSmooth_act g.down).of_subset (isScDomain_quad hN) (subset_univ _), fun _ _ _ => rfl⟩, ∀ c, (X.𝓕.S.G c).Param, inferInstance, inferInstance,
    inferInstance, X.𝓕.famPar, isScSmooth_famPar.of_subset (isScDomain_quad hN) inter_subset_left, fun x _ hx => ?_⟩
  refine smoothFamilyAt_hat (r := id) g (continuousAt_of_quad hN (continuousOn_of_isScSmooth (isScSmooth_famPar.of_subset (isScDomain_quad hN) inter_subset_left)) hx) fun c => ?_
  exact smoothGluingAt_famPar (fun y : X.Space => y.down.2) x c

/-- **The families of 12.1 within one full chart** exist: they are the families `p ↦ (Ψ(p) → Ψ(f ∗ p))`. -/
theorem hasTransition_self (hX : X.IsFull) {p₀ p₀' : X.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X.O) (Φ₀ : Building.Iso (glued p₀ hp) (glued p₀' hp')) : HasTransition hp hp' Φ₀ := by
  obtain ⟨g, rfl, hg⟩ := hX p₀ p₀' hp hp' Φ₀
  have hN : IsOpen {p : X.Sp 0 | p.1 ∈ glueOpen X.hB} := (isOpen_glueOpen X.hB).preimage continuous_fst
  refine ⟨_, act g, ∀ c, (X.𝓕.S.G c).Param, inferInstance, inferInstance, inferInstance, X.𝓕.famPar, hN, (mem_glueDom hp).1, (isScSmooth_act g).of_subset (isScDomain_quad hN) (subset_univ _),
    isScSmooth_famPar.of_subset (isScDomain_quad hN) inter_subset_left, rfl, fun p h => act_mem g h.1, fun p => famIso g p.2.1 (act_mem g p.2.1) rfl, ?_, fun p => ?_⟩
  · rintro ⟨p, h1, h2⟩ rfl y hy y' - h
    exact (famIso_pr g h1 _ rfl hy).trans ((hg y hy).symm.trans h)
  · refine smoothFamilyAt_act g (hr := fun p => p.2.1) (hr' := fun p => act_mem g p.2.1) (fun _ => rfl) ?_ fun c => smoothGluingAt_famPar (fun p => p.2.1) p c
    exact ((continuousOn_of_isScSmooth isScSmooth_famPar).continuousAt (hN.mem_nhds p.2.2)).comp continuous_subtype_val.continuousAt

/-- The gluing parameters of the targets of a core-smooth family are smooth functions of the parameters `θ`. -/
theorem SmoothFamilyAt.gluingAt' {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W} {p : T → X.Sp 0} {p' : T → X'.Sp 0}
    {R : T → (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X'.Y).S → Prop} {t₀ : T} (h : SmoothFamilyAt θ p p' R t₀) (c' : X'.I) : SmoothGluingAt θ (fun t => gpar (p' t) c') t₀ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨c, rfl⟩ := e.surjective c'
  obtain ⟨_, _, h1, -⟩ := h c
  exact h1.par'

/-- **Translations by the group.** -/
theorem IsSmoothGerm.transl {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (h : IsSmoothGerm hX hX' Φ S) (g : X'.Grp) :
    IsSmoothGerm hX hX' (fun x => GWMemoir.transl (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') g (Φ x)) S := by
  intro x₀ hx₀
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, P, i1, i2, i3, θ, hθ, hiso⟩ := h x₀ hx₀
  refine ⟨N, hN, hxN, ⟨act g.down ∘ f, IsScSmooth.comp (isScDomain_quad hN) (isScDomain_univ _) (isScSmooth_act g.down) hf (mapsTo_univ _ _), fun x hx hxN' => congrArg (act g.down) (hfe x hx hxN')⟩,
    P, i1, i2, i3, θ, hθ, fun x hx hxN' => ?_⟩
  have hc := continuousAt_of_quad hN (continuousOn_of_isScSmooth hθ) hxN'
  have h1 := hiso x hx hxN'
  have h2 := smoothFamilyAt_hat (hX := hX') (r := fun x => trTgt (Φ x)) g hc h1.gluingAt'
  have h3 := SmoothFamilyAt.comp (Φ := fun x => trIso (Φ x)) (Φ' := fun x => trIso (hX := hX') (hX' := hX') ((X'.uniformizer hX').hat (g, (Φ x).tgt)))
    (Ξ := fun x => trIso (hX := hX) (hX' := hX') (GWMemoir.transl (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') g (Φ x))) h1 h2 hc hc
    (Eventually.of_forall fun x => ⟨rfl, rfl, rfl, fun y y' y'' k1 k2 => trRel_comp _ (Φ x) (TransitionSet.mor_composable_of_src_eq_tgt rfl) rfl k1 k2⟩)
  exact h3.change (π := fun w => (w, w)) (contDiff_id.prodMk contDiff_id) fun _ => rfl

/-- **Compositions**, for a family `Ξ` which is the composite where it is defined. -/
theorem IsSmoothGerm.comp {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {Φ' : X'.Space → (X'.uniformizer hX').Trans (X''.uniformizer hX'')}
    {Ξ : X.Space → (X.uniformizer hX).Trans (X''.uniformizer hX'')} {S : Set X.Space} {S' : Set X'.Space} (h : IsSmoothGerm hX hX' Φ S) (h' : IsSmoothGerm hX' hX'' Φ' S') (hS : IsOpen S)
    (hS' : IsOpen S') (hsrc' : ∀ y ∈ S', trSrc (Φ' y) = y) (hct : ContinuousOn (fun x => trTgt (Φ x)) S)
    (hΞ : ∀ x ∈ S, trTgt (Φ x) ∈ S' → ∃ hc, Ξ x = TransitionSet.comp (Φ' (Φ x).tgt) (Φ x) hc) : IsSmoothGerm hX hX'' Ξ (S ∩ (fun x => trTgt (Φ x)) ⁻¹' S') := by
  let τ : X.Space → X'.Space := fun x => trTgt (Φ x)
  have hU : IsOpen (S ∩ τ ⁻¹' S') := hct.isOpen_inter_preimage hS hS'
  rintro x₀ ⟨hx₀, hy₀⟩
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, P, i1, i2, i3, θ, hθ, hiso⟩ := h x₀ hx₀
  obtain ⟨N', hN', hyN', ⟨f', hf', hfe'⟩, P', j1, j2, j3, θ', hθ', hiso'⟩ := h' _ hy₀
  obtain ⟨A, hA, hAS⟩ := X.isInducing_val.isOpen_iff.1 hS
  have hAm : ∀ x : X.Space, x ∈ S ↔ x.down.1 ∈ A := fun x => by rw [← hAS]; rfl
  have hτ : ∀ x ∈ S, x.down.1 ∈ N → (τ x).down.1 = f x.down.1 := fun x hx hxN' => hfe x hx hxN'
  have hfO : ∀ p ∈ X.O, p ∈ N → p ∈ A → f p ∈ X'.O := fun p hp h1 h2 => by
    rw [← hτ (ULift.up ⟨p, hp⟩) ((hAm _).2 h2) h1]; exact (τ _).down.2
  have hfN' : f x₀.down.1 ∈ N' := by rw [← hτ x₀ hx₀ hxN]; exact hyN'
  obtain ⟨M₁, hM₁, a1, a2, F₁, a3, a4⟩ := exists_ambient_comp hN hN' hA hf hf' x₀.down.2 hxN ((hAm _).1 hx₀) hfN' hfO
  obtain ⟨M₂, hM₂, b1, b2, F₂, b3, b4⟩ := exists_ambient_comp hN hN' hA hf hθ' x₀.down.2 hxN ((hAm _).1 hx₀) hfN' hfO
  have hM := (hM₁.inter hM₂).inter hN
  have hdM := isScDomain_quad hM
  have s1 : M₁ ∩ M₂ ∩ N ∩ X.quad ⊆ M₁ ∩ X.quad := fun p hp => ⟨hp.1.1.1, hp.2⟩
  have s2 : M₁ ∩ M₂ ∩ N ∩ X.quad ⊆ M₂ ∩ X.quad := fun p hp => ⟨hp.1.1.2, hp.2⟩
  have s3 : M₁ ∩ M₂ ∩ N ∩ X.quad ⊆ N ∩ X.quad := fun p hp => ⟨hp.1.2, hp.2⟩
  refine ⟨M₁ ∩ M₂ ∩ N, hM, ⟨⟨a1, b1⟩, hxN⟩, ⟨F₁, a3.of_subset hdM s1, ?_⟩, P × P', inferInstance, inferInstance, inferInstance, fun p => (θ p, F₂ p),
    isScSmooth_pair hdM (hθ.of_subset hdM s3) (b3.of_subset hdM s2), ?_⟩
  · rintro x ⟨hx, hx'⟩ ⟨⟨hx1, -⟩, hx2⟩
    obtain ⟨hc, e⟩ := hΞ x hx hx'
    have e1 := hτ x hx hx2
    have e2 : (trTgt (Φ' (τ x))).down.1 = f' (τ x).down.1 := hfe' (τ x) hx' (by rw [e1]; exact (a2 _ x.down.2 hx1).2.2)
    rw [a4 _ x.down.2 hx1, ← e1, ← e2, e]; rfl
  · rintro x ⟨hx, hx'⟩ ⟨⟨hx1, hx3⟩, hx2⟩
    have hx2' : (τ x).down.1 ∈ N' := by rw [hτ x hx hx2]; exact (a2 _ x.down.2 hx1).2.2
    have hτc : ContinuousAt τ x := hct.continuousAt (hS.mem_nhds hx)
    have hc1 := continuousAt_of_quad hN (continuousOn_of_isScSmooth hθ) hx2
    have hc2 : ContinuousAt (fun x : X.Space => θ' (τ x).down.1) x :=
      ContinuousAt.comp (g := fun y : X'.Space => θ' y.down.1) (f := τ) (continuousAt_of_quad hN' (continuousOn_of_isScSmooth hθ') hx2') hτc
    have h1 := hiso x hx hx2
    have h2 := (hiso' (τ x) hx' hx2').comp_map (r := τ) hτc
    have h3 := SmoothFamilyAt.comp (Φ := fun x => trIso (Φ x)) (Φ' := fun x => trIso (Φ' (τ x))) (Ξ := fun x => trIso (Ξ x)) h1 h2 hc1 hc2 (by
      filter_upwards [hU.mem_nhds ⟨hx, hx'⟩] with y hy
      obtain ⟨hc, e⟩ := hΞ y hy.1 hy.2
      have hs : trSrc (Φ' (τ y)) = τ y := hsrc' _ hy.2
      refine ⟨congrArg (fun z : X'.Space => z.down.1) hs, by rw [e]; rfl, by rw [e]; rfl, fun z z' z'' k1 k2 => ?_⟩
      change trRel (Ξ y) z z''
      rw [e]; exact trRel_comp _ _ hc hs k1 k2)
    refine h3.congr_param ?_
    have hv := X.isInducing_val.continuous.continuousAt (x := x)
    filter_upwards [hS.mem_nhds hx, hv.eventually (hN.mem_nhds hx2), hv.eventually (hM₂.mem_nhds hx3)] with y hy hy' hy2
    change (θ y.down.1, F₂ y.down.1) = (θ y.down.1, θ' (τ y).down.1)
    rw [hτ y hy hy', b4 _ y.down.2 hy2]

/-- **Inverses.** -/
theorem IsSmoothGerm.inv {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} {ginv : X'.Space → X.Space} (h : IsSmoothGerm hX hX' Φ S)
    (hsrc : ∀ x ∈ S, trSrc (Φ x) = x) (hd : X.polyfold.IsScDiffeoOn X'.polyfold (fun x => trTgt (Φ x)) ginv S ((fun x => trTgt (Φ x)) '' S)) :
    IsSmoothGerm hX' hX (fun y => (Φ (ginv y)).inv) ((fun x => trTgt (Φ x)) '' S) := by
  intro y₀ hy₀
  have hgS : ∀ y ∈ (fun x => trTgt (Φ x)) '' S, ginv y ∈ S := fun y hy => hd.mapsTo_inv hy
  have hU := hd.isScSmoothOn_inv.isOpen
  obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, hiso⟩ := h _ (hgS y₀ hy₀)
  obtain ⟨N', f, hN', hyN', hf, hfe⟩ := exists_ambient_of_isScSmoothOn hd.isScSmoothOn_inv hy₀
  obtain ⟨A, hA, hAS⟩ := X'.isInducing_val.isOpen_iff.1 hU
  have hAm : ∀ y : X'.Space, y ∈ (fun x => trTgt (Φ x)) '' S ↔ y.down.1 ∈ A := fun y => by rw [← hAS]; rfl
  obtain ⟨M, hM, a1, a2, G, a3, a4⟩ := exists_ambient_comp hN' hN hA hf hθ y₀.down.2 hyN' ((hAm _).1 hy₀) (by rw [← hfe y₀ hy₀ hyN']; exact hxN) fun p hp h1 h2 => by
    rw [← hfe (ULift.up ⟨p, hp⟩) ((hAm _).2 h2) h1]; exact (ginv _).down.2
  have hdM := isScDomain_quad (hM.inter hN')
  have s1 : M ∩ N' ∩ X'.quad ⊆ M ∩ X'.quad := fun p hp => ⟨hp.1.1, hp.2⟩
  have s2 : M ∩ N' ∩ X'.quad ⊆ N' ∩ X'.quad := fun p hp => ⟨hp.1.2, hp.2⟩
  refine ⟨M ∩ N', hM.inter hN', ⟨a1, hyN'⟩, ⟨f, hf.of_subset hdM s2, fun y hy hyN => ?_⟩, P, i1, i2, i3, G, a3.of_subset hdM s1, fun y hy hyN => ?_⟩
  · exact (congrArg (fun x : X.Space => x.down.1) (hsrc _ (hgS y hy))).trans (hfe y hy hyN.2)
  · have hgc : ContinuousAt ginv y := hd.isScSmoothOn_inv.continuousOn.continuousAt (hU.mem_nhds hy)
    have hx : (ginv y).down.1 ∈ N := by rw [hfe y hy hyN.2]; exact (a2 _ y.down.2 hyN.1).2.2
    have h1 := (SmoothFamilyAt.symm (Φ := fun x => trIso (Φ x)) (hiso _ (hgS y hy) hx)).comp_map (r := ginv) hgc
    have h2 := SmoothFamilyAt.congr (Φ := fun y => (trIso (Φ (ginv y))).symm) (Φ₁ := fun y => trIso (hX := hX') (hX' := hX) (Φ (ginv y)).inv) h1
      (Eventually.of_forall fun z => ⟨rfl, rfl, fun w _ w' k => (congrArg (fun F : Building.Iso (glued (trTgt (Φ (ginv z))).down.1 (trTgt (Φ (ginv z))).down.2) (glued (trSrc (Φ (ginv z))).down.1 (trSrc (Φ (ginv z))).down.2) =>
        F.φ.φ (pr _ w)) (trIso_inv (Φ (ginv z)))).trans k⟩)
    refine h2.congr_param ?_
    have hv := X'.isInducing_val.continuous.continuousAt (x := y)
    filter_upwards [hU.mem_nhds hy, hv.eventually (hN'.mem_nhds hyN.2), hv.eventually (hM.mem_nhds hyN.1)] with z hz hz' hz2
    rw [a4 _ z.down.2 hz2, hfe z hz hz']

/-! ## 4. The class CS -/

/-- **A uniformizer determines its chart**, by the names of the objects. -/
theorem uniformizer_injective (h : X.uniformizer hX = X'.uniformizer hX') : X = X' := by
  have h1 : ∀ Ψ : (buildings δ).Uniformizer, Ψ = X'.uniformizer hX' → ∀ q : Ψ.O, ∃ p, (Ψ.obj q).2 = some ⟨X', p⟩ := by rintro _ rfl q; exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := h1 _ h X.centerPt
  exact congrArg Sigma.fst (Option.some.inj hp)

end ChartData

open ChartData

variable {𝒞 : ChartData δ → Prop}

variable (δ 𝒞) in
/-- **The class CS of core-smooth families of transitions** between the charts at buildings (12.5): the regularity `IsSmoothGerm`, for the charts of the two uniformizers. -/
def buildingCS : CSPred (buildingUniformizers δ 𝒞) := fun Ψ Ψ' Φ S =>
  ∀ ⦃X : ChartData δ⦄ ⦃hX : X.IsFull⦄ ⦃X' : ChartData δ⦄ ⦃hX' : X'.IsFull⦄ (Φ₁ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')) (S₁ : Set X.Space), Ψ.1 = X.uniformizer hX →
    Ψ'.1 = X'.uniformizer hX' → HEq Φ Φ₁ → HEq S S₁ → IsSmoothGerm hX hX' Φ₁ S₁

/-- For the uniformizers of two charts this is the regularity `IsSmoothGerm`. -/
theorem buildingCS_iff {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull} (h : ∃ a, X.uniformizer hX ∈ (buildingUniformizers δ 𝒞).F a)
    (h' : ∃ a, X'.uniformizer hX' ∈ (buildingUniformizers δ 𝒞).F a) {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} :
    buildingCS δ 𝒞 ⟨X.uniformizer hX, h⟩ ⟨X'.uniformizer hX', h'⟩ Φ S ↔ IsSmoothGerm hX hX' Φ S := by
  refine ⟨fun H => H Φ S rfl rfl HEq.rfl HEq.rfl, fun H X₁ hX₁ X₁' hX₁' Φ₁ S₁ e e' k k' => ?_⟩
  obtain rfl := uniformizer_injective (hX := hX) (hX' := hX₁) e
  obtain rfl := uniformizer_injective (hX := hX') (hX' := hX₁') e'
  obtain rfl := eq_of_heq k
  obtain rfl := eq_of_heq k'
  exact H

/-- **The closure properties of the class CS** (12.5): it contains the families `q ↦ (g, q)`, and it is stable under translations by the groups, inversion and composition. -/
theorem csClosed_buildings : CSClosed (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) where
  hat := by
    rintro ⟨_, a, ha, X, hX, h𝒞, rfl⟩ g
    exact (buildingCS_iff _ _).2 (isSmoothGerm_hat hX g)
  transl := by
    rintro ⟨_, a, ha, X, hX, h𝒞, rfl⟩ ⟨_, a', ha', X', hX', h𝒞', rfl⟩ Φ S g h
    exact (buildingCS_iff _ _).2 (((buildingCS_iff _ _).1 h).transl g)
  inv := by
    rintro ⟨_, a, ha, X, hX, h𝒞, rfl⟩ ⟨_, a', ha', X', hX', h𝒞', rfl⟩ Φ S ginv h _ h2 h3
    exact (buildingCS_iff _ _).2 (((buildingCS_iff _ _).1 h).inv h2 h3)
  comp := by
    rintro ⟨_, a, ha, X, hX, h𝒞, rfl⟩ ⟨_, a', ha', X', hX', h𝒞', rfl⟩ ⟨_, a₂, ha₂, X₂, hX₂, h𝒞₂, rfl⟩ Φ Φ' S S' d h h' hS hS' _ hs' hc
    refine (buildingCS_iff _ _).2 (((buildingCS_iff _ _).1 h).comp ((buildingCS_iff _ _).1 h') hS hS' hs' hc fun x _ hx' => ?_)
    have hcc := TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hx')
    exact ⟨hcc, compGerm_eq _ _ _ _ _ hcc⟩

end SFT
