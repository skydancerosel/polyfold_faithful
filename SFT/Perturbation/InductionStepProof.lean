import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.EndBlindFamilies
import SFT.Perturbation.LocalCompactness

/-!
# The induction step

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Theorem 15.3.9; blueprint for the consistent perturbations, 5.4, 5.5.

Let the data of the classes before `a` satisfy the conditions (I1)–(I6). From the statements of `InductionStatements.lean`:

* **`exists_collar_all`** (F1.4): there is one functor `Λ` over an open set `V₀ ⊇ 𝒫_a`, given by the collar formula near every product of solutions, whose solutions with at least two floors, for connected `a`, are the products of solutions;
* **`exists_connected`** (F1.5): for connected `a`, `Λ` is extended to a neighbourhood of all solutions in the class, in general position (`exists_extension_endBlind_dbarJ`);
* **`exists_stepData`**: the sets are shrunk, once for each of (EB), the height, and the product formula; the solutions do not change;
* **`inductionStep`**: the induction step for connected and for not connected classes;
* **`exists_consistentPerturbation_of_statements`**: consistent perturbations from the statements.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- The statements of `InductionStatements.lean` together. -/
structure StepStatements (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop where
  collar : CollarExists K R
  unique : CollarUnique K R
  propagates : CollarPropagates K R
  solutions : CollarSolutions K R
  product : ProductFormulaNear K R
  onto : ProductsReducedOnto K R
  compact : ProductsCompact K R
  discs : CoherentDiscsExist K R

variable {R : CRRep δ} {ρ : EndStraightening H} {K' : Type} [DataKeys δ K'] {𝒟 : K' → ClassData δ} {a : K'}

/-! ## 1. The conditions for one class -/

/-- The conditions (I1)–(I6) for data `D` of the class `a`, formed with the data `𝒟` of the classes before `a`. -/
structure StepData (R : CRRep δ) (ρ : EndStraightening H) (𝒟 : K' → ClassData δ) (a : K') (D : ClassData δ) : Prop where
  isOpen_U : IsOpen D.U
  isOpen_Up : IsOpen D.Up
  sub : D.U ⊆ D.Up
  sub_class : D.Up ⊆ DataKeys.memSet a
  multi : (ebClass R).IsOver (R.over D.Up) (pullΛ R D.Λ)
  hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → DataKeys.Mem a α → buildingClass δ α ∈ D.U
  height : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ D.U → ((α.data.top + 1 : ℕ) : ℕ∞) ≤ DataKeys.ht (δ := δ) a
  generalPos : ∀ x, R.g x ∈ D.U → 0 < pullΛ R D.Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R D.Λ) x
  compact : IsCompact D.sols
  sols_conn : DataKeys.free (δ := δ) a → D.sols ∩ {q | 1 ≤ floors δ q.1} = prodSols 𝒟 a
  sols_not : ¬ DataKeys.free (δ := δ) a → D.sols = prodSols 𝒟 a
  collar : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCollar ρ 𝒟 a p D.Λ
  blind : DataKeys.free (δ := δ) a → EndBlind R D a
  disc : DataKeys.free (δ := δ) a → ∃ V, IsDiscField V D.d ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' D.sols → α ∈ V
  coherent : DataKeys.free (δ := δ) a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCoherent ρ 𝒟 a p D.d
  product : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ D.U → (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → letI := DataKeys.part a α; (∀ p : α.floorPieces, buildingClass δ (α.piece p) ∈ (𝒟 (DataKeys.key a α p)).U) →
    ∀ e : α.Forms, IsProductAt (D.Λ (formClass α e)) (fun p => (𝒟 (DataKeys.key a α p)).Λ) e

/-- The new data at `a` do not occur among the data of the pieces. -/
theorem piece_ne [DecidableEq K'] (hc : ModuliCompact δ) (h : EarlierGood R ρ 𝒟 a) (D : ClassData δ) {α : Building H 3 (δ.δ 0).δ} (hα : DataKeys.Mem a α) (ht : DataKeys.free (δ := δ) a → 1 ≤ α.data.top) (ha : ¬ DataKeys.IsEmpty (δ := δ) a)
    (hp : ∀ p, ((Function.update 𝒟 a D (DataKeys.key a α p)).U).Nonempty) (p : (DataKeys.part a α).idx) : DataKeys.key a α p ≠ a := by
  have h1 : ∀ p, ¬ DataKeys.IsEmpty (δ := δ) (DataKeys.key a α p) := fun p hp' => by
    have h2 := hp p
    have h3 : DataKeys.key a α p ≠ a := fun h3 => ha (h3 ▸ hp')
    rw [Function.update_of_ne h3, h.1 _ hp'] at h2
    exact h2.elim fun _ h => h
  intro h2
  have h3 := DataKeys.key_lt' hc hα ht h1 p
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem prodSols_update (hc : ModuliCompact δ) (h : EarlierGood R ρ 𝒟 a) (D : ClassData δ) (ha : ¬ DataKeys.IsEmpty (δ := δ) a) : prodSols (open Classical in Function.update 𝒟 a D) a = prodSols 𝒟 a := by
  classical
  ext q
  constructor
  · rintro ⟨α, h1, h2, h3, h4, h5⟩
    refine ⟨α, h1, h2, h3, h4, fun p => ?_⟩
    have h6 := piece_ne hc h D h2 h3 ha (fun p => ⟨_, (h5 p).1⟩) p
    have h7 := h5 p
    rwa [Function.update_of_ne h6] at h7
  · rintro ⟨α, h1, h2, h3, h4, h5⟩
    refine ⟨α, h1, h2, h3, h4, fun p => ?_⟩
    have h6 : (DataKeys.key a α p) ≠ a := fun h6 => by
      have h7 := DataKeys.key_lt' hc h2 h3 (fun p => h.notMem_empty ⟨_, (h5 p).1⟩) p
      rw [h6] at h7
      exact lt_irrefl _ h7
    rw [Function.update_of_ne h6]
    exact h5 p

/-- **The conditions `IsGood` for the updated family of data.** -/
theorem StepData.isGood (hc : ModuliCompact δ) (h : EarlierGood R ρ 𝒟 a) (ha : ¬ DataKeys.IsEmpty (δ := δ) a) {D : ClassData δ} (hD : StepData R ρ 𝒟 a D) : IsGood R ρ (open Classical in Function.update 𝒟 a D) a := by
  classical
  have hP := prodSols_update hc h D ha
  have e : (Function.update 𝒟 a D) a = D := Function.update_self _ _ _
  have hp : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → (fun b => Function.update 𝒟 a D (DataKeys.key a p b)) = fun b => 𝒟 (DataKeys.key a p b) := fun p t hp => by
    obtain ⟨h2, h3, -, h5⟩ := mem_prodSols.1 hp
    refine funext fun b => Function.update_of_ne (fun h6 => ?_) _ _
    have h7 := DataKeys.key_lt' hc h2 h3 (fun p => h.notMem_empty ⟨_, (h5 p).1⟩) b
    rw [h6] at h7
    exact lt_irrefl _ h7
  constructor
  case isOpen_U => rw [e]; exact hD.isOpen_U
  case isOpen_Up => rw [e]; exact hD.isOpen_Up
  case sub => rw [e]; exact hD.sub
  case sub_class => rw [e]; exact hD.sub_class
  case multi => rw [e]; exact hD.multi
  case hol => rw [e]; exact hD.hol
  case height => rw [e]; exact hD.height
  case generalPos => rw [e]; exact hD.generalPos
  case compact => rw [e]; exact hD.compact
  case sols_conn => rw [e, hP]; exact hD.sols_conn
  case sols_not => rw [e, hP]; exact hD.sols_not
  case collar =>
    intro p t hpt
    letI := DataKeys.part a p
    rw [hP] at hpt
    have h2 := hp p t hpt
    have e1 : (fun b => (Function.update 𝒟 a D (DataKeys.key a p b)).d) = fun b => (𝒟 (DataKeys.key a p b)).d := congrArg (fun F : (DataKeys.part a p).idx → ClassData δ => fun b => (F b).d) h2
    have e2 : (fun b => (Function.update 𝒟 a D (DataKeys.key a p b)).Λ) = fun b => (𝒟 (DataKeys.key a p b)).Λ := congrArg (fun F : (DataKeys.part a p).idx → ClassData δ => fun b => (F b).Λ) h2
    rw [e1, e2, e]
    exact hD.collar p t hpt
  case blind => rw [e]; exact hD.blind
  case disc => rw [e]; exact hD.disc
  case coherent =>
    intro hc' p t hpt
    letI := DataKeys.part a p
    rw [hP] at hpt
    have e1 : (fun b => (Function.update 𝒟 a D (DataKeys.key a p b)).d) = fun b => (𝒟 (DataKeys.key a p b)).d := congrArg (fun F : (DataKeys.part a p).idx → ClassData δ => fun b => (F b).d) (hp p t hpt)
    rw [e1, e]
    exact hD.coherent hc' p t hpt
  case product =>
    intro α h1 h2
    letI := DataKeys.part a α
    intro h3 e'
    rw [e] at h1 ⊢
    have h4 : DataKeys.Mem a α := (DataKeys.mem_memSet _ _).1 (hD.sub_class (hD.sub h1))
    have h5 : ∀ p, Function.update 𝒟 a D (DataKeys.key a α p) = 𝒟 (DataKeys.key a α p) := fun p => Function.update_of_ne (piece_ne hc h D h4 h2 ha (fun p => ⟨_, h3 p⟩) p) _ _
    have h6 : (fun p => (Function.update 𝒟 a D (DataKeys.key a α p)).Λ) = fun p => (𝒟 (DataKeys.key a α p)).Λ := funext fun p => by rw [h5 p]
    rw [h6]
    exact hD.product α h1 h2 (fun p => by have h7 := h3 p; rwa [h5 p] at h7) e'

/-! ## 2. Solutions in the model -/

theorem mem_sols_iff_scaledPairs (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {D : ClassData δ} {x : R.S.A.Obj} {t : ℝ} : (R.g x, t) ∈ D.sols ↔ (x, t) ∈ scaledPairs R.F (Icc 0 1) (R.over D.U) (pullΛ R D.Λ) := by
  obtain ⟨α, hα⟩ := exists_buildingClass (R.g x)
  have h1 := ClassData.mem_sols (D := D) (α := α) (t := t)
  rw [hα] at h1
  exact h1.trans (and_congr Iff.rfl (and_congr Iff.rfl (exists_form_iff hR D.Λ hα t).symm))

/-- **(I2)** from the compactness of the solutions in the orbit space. -/
theorem isCompact_sols (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {D : ClassData δ} (hU : IsOpen D.U) (h : (ebClass R).IsOver (R.over D.U) (pullΛ R D.Λ))
    (hK : IsCompact (R.S.A.X.π '' (scaledSol R.F (Icc 0 1) (pullΛ R D.Λ) ∩ R.over D.U))) : IsCompact D.sols := by
  have h1 := isCompact_image_scaledPairs' (R.isOpen_over hU) (R.isSaturated_over _) hF isCompact_Icc h.1 (fun x hx => (ebClass R).hasRepNear (h.2 x hx)) hK
  have h2 := h1.image (f := Prod.map R.S.γ id) (R.S.γ.continuous.prodMap continuous_id)
  rw [image_image] at h2
  convert h2 using 1
  ext ⟨z, t⟩
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := surjective_g R z
    exact ⟨(x, t), (mem_sols_iff_scaledPairs hR).1 hz, rfl⟩
  · rintro ⟨⟨x, t'⟩, hx, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (mem_sols_iff_scaledPairs hR).2 hx

/-- The time of a product of solutions lies in `[0, 1]`. -/
theorem time_mem {q : BldSpace δ × ℝ} (h : q ∈ prodSols 𝒟 a) : q.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨α, -, -, -, -, h5⟩ := h
  exact (h5 (Classical.arbitrary _)).2.1

/-- Solutions are points of level `1`. -/
theorem mem_levelSet_of_sol (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λ : R.S.A.W → ℚ≥0} {x : R.S.A.Obj} (hrep : HasRepNear Λ x) (h : 0 < Λ (R.F x)) : x ∈ R.S.A.X.PObj.levelSet 1 :=
  mem_iInter.1 (mem_smoothSet_of_mem_scaledSol hF.2 hrep (Θ := {1}) ((mem_scaledSol_one hF.1.1.1).2 h)) 1

/-! ## 3. The multisection near the products of solutions -/

/-- **One functor near all products of solutions** (F1.4). -/
theorem exists_collar_all (I : StepStatements K' R) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) :
    ∃ (V₀ : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), IsOpen V₀ ∧ V₀ ⊆ DataKeys.memSet a ∧ Prod.fst '' prodSols 𝒟 a ⊆ V₀ ∧ (ebClass R).IsOver (R.over V₀) (pullΛ R Λ) ∧
      (∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCollar stdRho 𝒟 a p Λ ∧ HasNeckRep R Λ (buildingClass δ p)) ∧
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V₀ → (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a := by
  classical
  let K : Set R.S.A.Obj := R.over (Prod.fst '' prodSols 𝒟 a)
  have hK : IsCompact (R.S.A.X.π '' K) := by
    rw [← R.S.γ.isCompact_image, image_image]
    have h1 : (fun x => R.S.γ (R.S.A.X.π x)) '' K = Prod.fst '' prodSols 𝒟 a := image_preimage_eq _ (surjective_g R)
    rw [h1]
    exact (I.compact hc 𝒟 a h).image continuous_fst
  have h1 : ∀ x : K, ∃ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), buildingClass δ p = R.g x ∧ (buildingClass δ p, t) ∈ prodSols 𝒟 a := by
    rintro ⟨x, ⟨z, t⟩, hz, hzx⟩
    obtain ⟨p, hp⟩ := exists_buildingClass (R.g x)
    refine ⟨p, t, hp, ?_⟩
    rw [show (buildingClass δ p : BldSpace δ) = z from hp.trans hzx.symm]
    exact hz
  choose p t hp hpt using h1
  choose V Λ hV hpV hΛ hcol hneck using fun x : K => I.collar hc 𝒟 a h (p x) (t x) (hpt x)
  choose V' hV' hpV' hprop using fun x : K => I.propagates hc 𝒟 a h (p x) (t x) (hpt x) (Λ x) (hcol x)
  -- the gluing along `K`
  obtain ⟨O, o1, o2, o3, Λ₀, o4, o5⟩ := (ebClass R).exists_glue hK (fun x => R.over (V x ∩ V' x)) (fun x => R.isOpen_over ((hV x).inter (hV' x))) (fun x => R.isSaturated_over _)
    (fun x => ⟨by rw [← hp x]; exact hpV x, by rw [← hp x]; exact hpV' x⟩) (fun x => pullΛ R (Λ x)) (fun x => (hΛ x).mono fun y hy => hy.1) fun x y hy => by
      obtain ⟨W, w1, w2, w3⟩ := I.unique hc 𝒟 a h (p y) (t y) (hpt y) _ _ (hprop x (p y) (t y) (hpt y) (by rw [hp y]; exact hy.2)) (hcol y)
      exact eqNear_pullΛ R w1 w3 (by rw [← hp y]; exact w2)
  obtain ⟨V₁, v1, v2⟩ := exists_over_eq R o1 o2
  rw [← v2] at o4 o3
  obtain ⟨Λ', hΛ'⟩ := exists_pullΛ R o4.1
  have hov : (ebClass R).IsOver (R.over V₁) (pullΛ R Λ') := o4.congr (R.isOpen_over v1) hΛ'
  -- near the points of `K` the functor is the given one
  have key : ∀ x : K, ∃ W : Set (BldSpace δ), IsOpen W ∧ R.g x ∈ W ∧ ∀ w, formBase w ∈ W → Λ' w = Λ x w := fun x => by
    refine exists_eq_of_eqNear R ?_
    obtain ⟨O', q1, q2, q3⟩ := o5 x
    exact ⟨O' ∩ R.over V₁, q1.inter (R.isOpen_over v1), ⟨q2, o3 x.2⟩, fun w hw => (hΛ' w hw.2).trans (q3 w hw.1)⟩
  have hall : ∀ (q : Building H 3 (δ.δ 0).δ) (s : ℝ), (buildingClass δ q, s) ∈ prodSols 𝒟 a → IsCollar stdRho 𝒟 a q Λ' ∧ HasNeckRep R Λ' (buildingClass δ q) := fun q s hq => by
    obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ q)
    let y : K := ⟨x, (buildingClass δ q, s), hq, hx.symm⟩
    have e1 : buildingClass δ (p y) = buildingClass δ q := (hp y).trans hx
    obtain ⟨W, w1, w2, w3⟩ := key y
    have w2' : buildingClass δ q ∈ W := by rw [← hx]; exact w2
    have h2 := hprop y q s hq (by rw [← e1]; exact hpV' y)
    refine ⟨IsCollar.congr h2 w1 w2' w3, HasNeckRep.congr ?_ w1 w2' w3⟩
    rw [← e1]
    exact hneck y
  choose W hW hpW hsol using fun x : K => I.solutions hc 𝒟 a h (p x) (t x) (hpt x) Λ' (hall (p x) (t x) (hpt x)).1
  refine ⟨V₁ ∩ DataKeys.memSet a ∩ ⋃ x, W x, Λ', (v1.inter (DataKeys.isClopen_memSet a).2).inter (isOpen_iUnion hW), fun z hz => hz.1.2, ?_, hov.mono fun y hy => hy.1.1, hall, ?_⟩
  · rintro _ ⟨⟨z, s⟩, hz, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_g R z
    have hx : x ∈ K := ⟨_, hz, rfl⟩
    refine ⟨⟨o3 hx, ?_⟩, mem_iUnion.2 ⟨⟨x, hx⟩, by have := hpW ⟨x, hx⟩; rwa [hp] at this⟩⟩
    obtain ⟨α, h1, h2, -⟩ := hz
    change R.g x ∈ _
    rw [show R.g x = buildingClass δ α from h1.symm]
    exact (DataKeys.mem_memSet _ _).2 h2
  · intro α hα ht s hs
    obtain ⟨x, hx⟩ := mem_iUnion.1 hα.2
    exact hsol x α hx ht s hs

/-! ## 4. Shrinking -/

/-- **The data of the class**, from a functor in general position over an open set `U⁺` with compact solutions: the set `U ⊆ U⁺` is a neighbourhood of the solutions which is small enough for (EB), for the bound of the number of floors, and for the product formula. -/
theorem exists_stepData (I : StepStatements K' R) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) (ha : ¬ DataKeys.IsEmpty (δ := δ) a)
    {Up : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hUp : IsOpen Up) (hUa : Up ⊆ DataKeys.memSet a) (hΛ : (ebClass R).IsOver (R.over Up) (pullΛ R Λ))
    (hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → DataKeys.Mem a α → buildingClass δ α ∈ Up) (hgp : ∀ x, R.g x ∈ Up → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x)
    (hK : IsCompact (ClassData.sols ⟨Up, Up, Λ, fun _ _ => Classical.arbitrary _⟩))
    (hs : ∀ α : Building H 3 (δ.δ 0).δ, (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → ∀ s : ℝ, (buildingClass δ α, s) ∈ ClassData.sols ⟨Up, Up, Λ, fun _ _ => Classical.arbitrary _⟩ ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a)
    (hcol : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCollar stdRho 𝒟 a p Λ ∧ HasNeckRep R Λ (buildingClass δ p)) : ∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ D.Up = Up ∧ D.Λ = Λ := by
  classical
  set 𝒦 : Set (BldSpace δ × ℝ) := ClassData.sols ⟨Up, Up, Λ, fun _ _ => Classical.arbitrary _⟩ with h𝒦
  let K : Set (BldSpace δ) := Prod.fst '' 𝒦
  have hKc : IsCompact K := hK.image continuous_fst
  have hKU : K ⊆ Up := by rintro _ ⟨q, hq, rfl⟩; exact hq.1
  -- products of solutions
  have hP : ∀ z ∈ K, (DataKeys.free (δ := δ) a → 1 ≤ floors δ z) → ∃ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), buildingClass δ p = z ∧ (buildingClass δ p, t) ∈ prodSols 𝒟 a := by
    rintro _ ⟨⟨z, t⟩, hq, rfl⟩ ht
    obtain ⟨p, rfl⟩ := exists_buildingClass z
    exact ⟨p, t, rfl, (hs p ht t).1 hq⟩
  have hPt : ∀ q ∈ prodSols 𝒟 a, q ∈ 𝒦 := by
    rintro ⟨z, t⟩ ⟨p, h1, h2, h3, h4⟩
    replace h1 : buildingClass δ p = z := h1
    subst h1
    exact (hs p h3 t).2 ⟨p, rfl, h2, h3, h4⟩
  -- (EB)
  have hEB : ∃ U₁ : Set (BldSpace δ), IsOpen U₁ ∧ K ⊆ U₁ ∧ U₁ ⊆ Up ∧ (DataKeys.free (δ := δ) a → ∃ (k : ℕ) (C : Fin k → EBSet R Λ Up a), (∀ j, R.g (C j).x ∈ K) ∧ U₁ ⊆ ⋃ j, (C j).M) := by
    by_cases hca : DataKeys.free (δ := δ) a
    · have hn : ∀ z ∈ K, HasNeckRep R Λ z := fun z hz => by
        by_cases h0 : floors δ z = 0
        · exact hasNeckRep_of_interior hΛ (hKU hz) (hUa (hKU hz)) hca h0
        · obtain ⟨p, t, rfl, hp⟩ := hP z hz fun _ => Nat.one_le_iff_ne_zero.2 h0
          exact (hcol p t hp).2
      obtain ⟨U₁, h1, h2, h3, h4⟩ := endBlind_of_hasNeckRep hUp hUa hKc hKU hn
      exact ⟨U₁, h1, h2, h3, fun _ => h4⟩
    · exact ⟨Up, hUp, hKU, subset_rfl, fun h => absurd h hca⟩
  obtain ⟨U₁, u1, u2, u3, u4⟩ := hEB
  -- the height
  let U₂ : Set (BldSpace δ) := {z | ((floors δ z + 1 : ℕ) : ℕ∞) ≤ DataKeys.ht (δ := δ) a}
  have hU₂ : IsOpen U₂ := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [(isOpen_floors_le (floors δ z)).mem_nhds (show z ∈ {z' : BldSpace δ | floors δ z' ≤ floors δ z} from le_refl (floors δ z))] with z' hz'
    exact le_trans (Nat.cast_le.2 (Nat.succ_le_succ hz')) (show ((floors δ z + 1 : ℕ) : ℕ∞) ≤ DataKeys.ht (δ := δ) a from hz)
  have hKU₂ : K ⊆ U₂ := fun z hz => by
    by_cases h0 : floors δ z = 0
    · change ((floors δ z + 1 : ℕ) : ℕ∞) ≤ DataKeys.ht (δ := δ) a
      rw [h0]
      obtain ⟨α, rfl⟩ := exists_buildingClass z
      by_cases hca : DataKeys.free (δ := δ) a
      · have h1 : DataKeys.Mem a α := (DataKeys.mem_memSet a α).1 (hUa (hKU hz))
        have h2 := DataKeys.le_ht a α h1 fun c => (DataKeys.piece_iso a α h1 hca h0 c).1.symm ▸ ha
        rwa [show α.data.top = 0 from h0] at h2
      · obtain ⟨p, t, h1, hp⟩ := hP _ hz fun h => absurd h hca
        obtain ⟨h2, -, -, h5⟩ := mem_prodSols.1 hp
        exact DataKeys.one_le_ht h2 fun p => h.notMem_empty ⟨_, (h5 p).1⟩
    · obtain ⟨p, t, rfl, hp⟩ := hP z hz fun _ => Nat.one_le_iff_ne_zero.2 h0
      obtain ⟨h2, h3, -, h5⟩ := mem_prodSols.1 hp
      exact DataKeys.le_ht a p h2 fun p => h.notMem_empty ⟨_, (h5 p).1⟩
  -- the product formula
  choose VP hVP hpVP hprod using fun q : {q : Building H 3 (δ.δ 0).δ × ℝ // (buildingClass δ q.1, q.2) ∈ prodSols 𝒟 a} => I.product hc 𝒟 a h q.1.1 q.1.2 q.2 Λ (hcol _ _ q.2).1
  let U₃ : Set (BldSpace δ) := (⋃ q, VP q) ∪ {z | DataKeys.free (δ := δ) a ∧ floors δ z ≤ 0}
  have hU₃ : IsOpen U₃ := by
    refine (isOpen_iUnion hVP).union ?_
    by_cases hca : DataKeys.free (δ := δ) a
    · simpa [hca] using isOpen_floors_le (δ := δ) (J := J) 0
    · simp [hca]
  have hKU₃ : K ⊆ U₃ := fun z hz => by
    by_cases h0 : DataKeys.free (δ := δ) a ∧ floors δ z ≤ 0
    · exact Or.inr h0
    · obtain ⟨p, t, rfl, hp⟩ := hP z hz fun hca => Nat.one_le_iff_ne_zero.2 fun h1 => h0 ⟨hca, h1.le⟩
      exact Or.inl (mem_iUnion.2 ⟨⟨(p, t), hp⟩, hpVP ⟨(p, t), hp⟩⟩)
  -- the discs
  have hd : ∃ d : DiscFam δ, DataKeys.free (δ := δ) a → (∃ V, IsDiscField V d ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ K → α ∈ V) ∧
      ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCoherent stdRho 𝒟 a p d := by
    by_cases hca : DataKeys.free (δ := δ) a
    · obtain ⟨V, d, d1, d2, d3⟩ := I.discs hc 𝒟 a h hca K hKc (hKU.trans hUa) (image_mono hPt) fun α hα ht => by
        obtain ⟨p, t, h1, h2⟩ := hP _ hα fun _ => ht
        exact ⟨t, h1 ▸ h2⟩
      exact ⟨d, fun _ => ⟨⟨V, d1, d2⟩, d3⟩⟩
    · exact ⟨fun _ _ => Classical.arbitrary _, fun h => absurd h hca⟩
  obtain ⟨d, hd⟩ := hd
  -- the data
  have hsub : U₁ ∩ U₂ ∩ U₃ ⊆ Up := fun z hz => u3 hz.1.1
  have hKf : K ⊆ U₁ ∩ U₂ ∩ U₃ := fun z hz => ⟨⟨u2 hz, hKU₂ hz⟩, hKU₃ hz⟩
  have e : ClassData.sols ⟨U₁ ∩ U₂ ∩ U₃, Up, Λ, d⟩ = 𝒦 := Subset.antisymm (fun q hq => ⟨hsub hq.1, hq.2⟩) fun q hq => ⟨hKf (mem_image_of_mem _ hq), hq.2⟩
  have hs' : ∀ q ∈ 𝒦, (DataKeys.free (δ := δ) a → 1 ≤ floors δ q.1) → q ∈ prodSols 𝒟 a := by
    rintro ⟨z, t⟩ hq ht
    obtain ⟨p, rfl⟩ := exists_buildingClass z
    exact (hs p ht t).1 hq
  refine ⟨⟨U₁ ∩ U₂ ∩ U₃, Up, Λ, d⟩, ?_, rfl, rfl⟩
  constructor
  case isOpen_U => exact (u1.inter hU₂).inter hU₃
  case isOpen_Up => exact hUp
  case sub => exact hsub
  case sub_class => exact hUa
  case multi => exact hΛ
  case hol =>
    intro α hα hαa
    refine hKf ⟨(buildingClass δ α, 0), ?_, rfl⟩
    have h1 := hol α hα hαa
    obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
    obtain ⟨e, he⟩ := ((ebClass R).hasRepNear (hΛ.2 x (show R.g x ∈ Up by rw [hx]; exact h1))).exists_pos
    obtain ⟨β, e', h4⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π (e : R.S.A.W)))
    have h5 : buildingClass δ β = buildingClass δ α := by
      rw [← hx, ← formBase_formClass β e', h4, formBase_Γ, show R.S.A.P (e : R.S.A.W) = x from e.2]
    obtain ⟨f⟩ := buildingClass_eq.1 h5
    refine ClassData.mem_sols.2 ⟨h1, ⟨le_rfl, zero_le_one⟩, f.actCLE e', by rw [formClass_iso, h4]; exact he, ?_⟩
    rw [zero_smul]
    exact Building.cr_eq_zero_iff.2 hα
  case height => exact fun α hα => hα.1.2
  case generalPos => exact fun x hx hpos => hgp x (hsub hx) hpos
  case compact => rw [e]; exact hK
  case sols_conn =>
    intro hca
    rw [e]
    refine Subset.antisymm (fun q hq => hs' q hq.1 fun _ => hq.2) fun q hq => ⟨hPt q hq, ?_⟩
    obtain ⟨p, h1, -, h3, -⟩ := hq
    change 1 ≤ floors δ q.1
    rw [← h1]
    exact h3 hca
  case sols_not =>
    intro hca
    rw [e]
    exact Subset.antisymm (fun q hq => hs' q hq fun h => absurd h hca) hPt
  case collar => exact fun p t hp => (hcol p t hp).1
  case blind =>
    intro hca
    obtain ⟨k, C, c1, c2⟩ := u4 hca
    refine ⟨k, C, fun j => ?_, fun z hz => c2 hz.1.1⟩
    rw [e]
    exact c1 j
  case disc => intro hca; rw [e]; exact (hd hca).1
  case coherent => exact fun hca => (hd hca).2
  case product =>
    intro α hα ht
    letI := DataKeys.part a α
    intro hp e'
    rcases hα.2 with h1 | ⟨h1, h2⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h1
      exact hprod q α hq ht hp e'
    · exact absurd ((ht h1).trans h2) (Nat.not_succ_le_zero 0)

/-! ## 5. The step -/

/-- Products of solutions are in general position, in the form of the extension theorem. -/
theorem onto_of_pos (I : StepStatements K' R) (hn : 2 ≤ n) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) {V : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hV : IsOpen V)
    (hΛ : (ebClass R).IsOver (R.over V) (pullΛ R Λ)) (hcol : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCollar stdRho 𝒟 a p Λ ∧ HasNeckRep R Λ (buildingClass δ p))
    (hsol : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a)
    (x : R.S.A.X.PObj.Level 1) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ V) (ht : DataKeys.free (δ := δ) a → 1 ≤ floors δ (R.g (R.S.A.X.PObj.levelVal 1 x))) (hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) : IsReducedOntoAtPt R.F (pullΛ R Λ) x := by
  obtain ⟨α, hα⟩ := exists_buildingClass (R.g (R.S.A.X.PObj.levelVal 1 x))
  rw [← hα] at hx ht
  have h1 := (exists_form_iff hR Λ hα 1).1 ⟨⟨_, hs _⟩, hpos, by rw [one_smul]⟩
  have h2 := (hsol α hx ht 1 ⟨zero_le_one, le_rfl⟩).1 h1
  exact I.onto hc hn hR 𝒟 a h α h2 Λ V hV hx hΛ (hcol α 1 h2).1 x hα.symm

/-- **The step for the classes which are not connected** (F1.6). -/
theorem exists_not_connected (I : StepStatements K' R) (hn : 2 ≤ n) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) (ha : ¬ DataKeys.IsEmpty (δ := δ) a) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hca : ¬ DataKeys.free (δ := δ) a) :
    ∃ D : ClassData δ, StepData R stdRho 𝒟 a D := by
  have hF := (isTameFredholm_dbarJ hn δ R hR).1
  obtain ⟨V₀, Λ, h1, h2, h3, h4, h5, h6⟩ := exists_collar_all I hc h
  have h7 : ∀ (α : Building H 3 (δ.δ 0).δ) (s : ℝ), (buildingClass δ α, s) ∈ ClassData.sols ⟨V₀, V₀, Λ, fun _ _ => Classical.arbitrary _⟩ ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a := fun α s => by
    rw [ClassData.mem_sols]
    constructor
    · exact fun ⟨j1, j2, j3⟩ => (h6 α j1 (fun h => absurd h hca) s j2).1 j3
    · intro j
      have j1 := h3 (mem_image_of_mem _ j)
      exact ⟨j1, time_mem j, (h6 α j1 (fun h => absurd h hca) s (time_mem j)).2 j⟩
  refine (fun ⟨D, hD, _⟩ => ⟨D, hD⟩ : (∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ D.Up = _ ∧ D.Λ = _) → _) (exists_stepData I hc h ha h1 h2 h4 (fun α hα hαa => h3 ⟨_, mem_prodSols_zero hc h hα hαa fun h => absurd h hca, rfl⟩) (fun x hx hpos => ?_) ?_ (fun α _ s => h7 α s) h5)
  · have hx1 := mem_levelSet_of_sol hF ((ebClass R).hasRepNear (h4.2 x hx)) hpos
    exact ⟨hx1, onto_of_pos I hn hc h hR hF.1.1.1 h1 h4 h5 h6 (R.S.A.X.PObj.levelMk 1 x hx1) hx (fun h => absurd h hca) hpos⟩
  · convert I.compact hc 𝒟 a h using 1
    ext ⟨z, s⟩
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    exact h7 α s

/-- The holomorphic buildings of one class form a compact set. -/
theorem isCompact_solutionSet_class (hc : ModuliCompact δ) (a : BClass H) : IsCompact ((dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ∩ classSet δ a) := by
  convert (hc a.1 a.2).inter_right (isClopen_classSet (δ := δ) a).1 using 1
  ext z
  refine and_congr_left fun hz => ?_
  obtain ⟨α, rfl, hα⟩ := hz
  constructor
  · intro h
    exact ⟨α, rfl, (mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions α).1 h, congrArg Prod.fst hα, (Building.totalArea_eq α.1).trans_le (congrArg Prod.snd hα).le⟩
  · rintro ⟨β, h1, h2, -⟩
    rw [← h1]
    exact (mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions β).2 h2

/-- The holomorphic buildings with one key form a compact set. -/
theorem isCompact_solutionSet_key (hc : ModuliCompact δ) (a : K') : IsCompact ((dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ∩ DataKeys.memSet a) := by
  convert (isCompact_solutionSet_class hc (DataKeys.cls (δ := δ) a)).inter_right (DataKeys.isClopen_memSet (δ := δ) a).1 using 1
  rw [inter_assoc, inter_eq_right.2 (?_ : DataKeys.memSet a ⊆ classSet δ (DataKeys.cls (δ := δ) a))]
  intro z hz
  obtain ⟨α, rfl⟩ := exists_buildingClass z
  exact mem_classSet_iff.2 (DataKeys.cls_eq a α ((DataKeys.mem_memSet a α).1 hz))

/-- **The step for the connected classes** (F1.5), for a class `𝒞` of germs of multisections which satisfies (EB) and has cut-offs and families, from a functor `Λ` over a neighbourhood of the products of solutions which belongs to `𝒞` (`exists_collar_all`). The functor of the new data belongs to `𝒞` over `U⁺`. -/
theorem exists_connected_of_class (I : StepStatements K' R) (hn : 2 ≤ n) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) (ha : ¬ DataKeys.IsEmpty (δ := δ) a) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hca : DataKeys.free (δ := δ) a)
    (𝒞 : MultisectionGermClass R.S.A) (heb : ∀ {O : Set R.S.A.Obj} {Λ : R.S.A.W → ℚ≥0}, 𝒞.IsOver O Λ → (ebClass R).IsOver O Λ) (hcut : 𝒞.HasCutoffs) (hfam : 𝒞.HasFamilies R.F R.S.A.X.PObj.boundary)
    (hcol : ∃ (V₀ : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), IsOpen V₀ ∧ V₀ ⊆ DataKeys.memSet a ∧ Prod.fst '' prodSols 𝒟 a ⊆ V₀ ∧ 𝒞.IsOver (R.over V₀) (pullΛ R Λ) ∧
      (∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCollar stdRho 𝒟 a p Λ ∧ HasNeckRep R Λ (buildingClass δ p)) ∧
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V₀ → (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a) :
    ∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ 𝒞.IsOver (R.over D.Up) (pullΛ R D.Λ) := by
  have hF := (isTameFredholm_dbarJ hn δ R hR).1
  obtain ⟨V₀, Λ, h1, h2, h3, h4', h5, h6⟩ := hcol
  have h4 := heb h4'
  -- the solutions over the boundary
  have hbd : ∀ x : R.S.A.Obj, x ∈ scaledSol R.F (Icc 0 1) (pullΛ R Λ) ∩ R.over V₀ ∩ R.S.A.X.PObj.boundary ↔ R.g x ∈ Prod.fst '' prodSols 𝒟 a := fun x => by
    obtain ⟨α, hα⟩ := exists_buildingClass (R.g x)
    constructor
    · rintro ⟨⟨⟨s, hs, j⟩, j1⟩, j2⟩
      rw [mem_boundary_iff, ← hα] at j2
      exact ⟨_, (h6 α (hα ▸ j1) (fun _ => j2) s hs).1 ((exists_form_iff hR Λ hα s).1 j), hα⟩
    · rintro ⟨⟨z, s⟩, j, rfl : z = R.g x⟩
      rw [← hα] at j
      have j1 := h3 (mem_image_of_mem _ j)
      have j2 := (mem_prodSols.1 j).2.1
      refine ⟨⟨⟨s, time_mem j, (exists_form_iff hR Λ hα s).2 ((h6 α j1 j2 s (time_mem j)).2 j)⟩, ?_⟩, ?_⟩
      · change R.g x ∈ V₀
        rw [← hα]; exact j1
      · rw [mem_boundary_iff, ← hα]; exact j2 hca
  have hB : IsCompact (R.S.A.X.π '' (scaledSol R.F (Icc 0 1) (pullΛ R Λ) ∩ R.over V₀ ∩ R.S.A.X.PObj.boundary)) := by
    rw [← R.S.γ.isCompact_image, image_image]
    have j : (fun x => R.S.γ (R.S.A.X.π x)) '' (scaledSol R.F (Icc 0 1) (pullΛ R Λ) ∩ R.over V₀ ∩ R.S.A.X.PObj.boundary) = Prod.fst '' prodSols 𝒟 a := by
      rw [show scaledSol R.F (Icc 0 1) (pullΛ R Λ) ∩ R.over V₀ ∩ R.S.A.X.PObj.boundary = R.g ⁻¹' (Prod.fst '' prodSols 𝒟 a) from ext hbd]
      exact image_preimage_eq _ (surjective_g R)
    rw [j]
    exact (I.compact hc 𝒟 a h).image continuous_fst
  have hsolset : ∀ z : BldSpace δ, z ∈ (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ↔ z ∈ R.g '' solutionSet R.S.A.P R.F := fun z => by
    rw [← hR, SectionRep.solutionSet_eq]
  -- the extension
  obtain ⟨U, V, Λ', e1, e2, e3, e4, e5, e6, e7, e8, e9, -, e10, e11, e12, -, e13⟩ := exists_extension_generalPosition_dbarJ hn δ (DataKeys.isClopen_memSet (δ := δ) a).2 (isCompact_solutionSet_key hc a) R hR 𝒞 hcut hfam
    (R.isOpen_over h1) (R.isSaturated_over _) h4' (fun x hx => by
      obtain ⟨α, hα⟩ := exists_buildingClass (R.g x)
      have j1 : α.IsHolomorphic := (mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)).1 ((hsolset _).2 ⟨x, hx.1.1, hα.symm⟩)
      have j2 : DataKeys.Mem a α := (DataKeys.mem_memSet _ _).1 (by rw [hα]; exact hx.1.2)
      have j3 := hx.2
      rw [mem_boundary_iff, ← hα] at j3
      change R.g x ∈ V₀
      rw [← hα]
      exact h3 ⟨_, mem_prodSols_zero hc h j1 j2 fun _ => j3, rfl⟩) hB
    (fun x hx hpos => onto_of_pos I hn hc h hR hF.1.1.1 h1 h4 h5 h6 x hx.1 (fun _ => (mem_boundary_iff R).1 hx.2) hpos) fun x hx => h2 hx.1.2
  obtain ⟨Ub, u1, rfl⟩ := exists_over_eq R e1 e2
  obtain ⟨Vb, v1, rfl⟩ := exists_over_eq R e6 e7
  obtain ⟨Λb, hΛb⟩ := exists_pullΛ R e10.1
  have hover := e10.congr (R.isOpen_over u1) hΛb
  have heq : ∀ w, formBase w ∈ Ub ∩ Vb → Λb w = Λ w := eq_of_pullΛ_eq R fun w hw => (hΛb w hw.1).trans (e11 w hw)
  have hVV : Vb ⊆ V₀ := (over_subset_iff R).1 e8
  have hUVb : ∀ z ∈ Ub, 1 ≤ floors δ z → z ∈ Vb := fun z hz ht => by
    obtain ⟨x, rfl⟩ := surjective_g R z
    exact e9 ⟨hz, (mem_boundary_iff R).2 ht⟩
  have hPU : Prod.fst '' prodSols 𝒟 a ⊆ Ub := fun z hz => by
    obtain ⟨x, rfl⟩ := surjective_g R z
    exact e5 ((hbd x).2 hz)
  have hfl : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → buildingClass δ p ∈ Ub ∩ Vb := fun p t hp =>
    have j := hPU (mem_image_of_mem _ hp)
    ⟨j, hUVb _ j ((mem_prodSols.1 hp).2.1 hca)⟩
  refine (fun ⟨D, hD, d1, d2⟩ => ⟨D, hD, by rw [d1, d2]; exact hover⟩ : (∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ D.Up = Ub ∧ D.Λ = Λb) → _) (exists_stepData I hc h ha u1 ((over_subset_iff R).1 e3) (heb hover) (fun α hα hαa => ?_) (fun x hx hpos => ?_) ?_ (fun α ht s => ?_) fun p t hp =>
    ⟨(h5 p t hp).1.congr (u1.inter v1) (hfl p t hp) heq, (h5 p t hp).2.congr (u1.inter v1) (hfl p t hp) heq⟩)
  · obtain ⟨x, hx, hxα⟩ := (hsolset _).1 ((mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)).2 hα)
    replace hxα : R.g x = buildingClass δ α := hxα
    rw [← hxα]
    exact e4 ⟨hx, show R.g x ∈ _ by rw [hxα]; exact (DataKeys.mem_memSet _ _).2 hαa⟩
  · have hE : EqNear (pullΛ R Λb) Λ' x := ⟨_, R.isOpen_over u1, hx, hΛb⟩
    have j : R.S.A.P (R.F x) = x := hF.1.1.1 x
    rw [hΛb _ (by rw [j]; exact hx)] at hpos
    obtain ⟨hx1, h2⟩ := e13 x hx hpos
    exact ⟨hx1, IsReducedOntoAtPt.congr hF (𝒞.hasRepNear (e10.2 x hx)) hE h2⟩
  · refine isCompact_sols hR hF u1 (heb hover) ?_
    convert e12 using 2
    ext x
    refine and_congr_left fun hx => exists_congr fun s => and_congr_right fun _ => exists_congr fun e => and_congr_left fun _ => ?_
    rw [hΛb _ (by rw [show R.S.A.P (e : R.S.A.W) = x from e.2]; exact hx)]
  · have key : buildingClass δ α ∈ Ub → ∀ e : α.Forms, Λb (formClass α e) = Λ (formClass α e) := fun j e => heq _ ⟨j, hUVb _ j (ht hca)⟩
    rw [ClassData.mem_sols]
    constructor
    · rintro ⟨j1, j2, e, j3, j4⟩
      exact (h6 α (hVV (hUVb _ j1 (ht hca))) ht s j2).1 ⟨e, key j1 e ▸ j3, j4⟩
    · intro j
      have j1 := hfl α s j
      obtain ⟨e, j3, j4⟩ := (h6 α (hVV j1.2) ht s (time_mem j)).2 j
      exact ⟨j1.1, time_mem j, e, (key j1.1 e).symm.subst (motive := fun x => 0 < x) j3, j4⟩

/-- **The step for the connected classes** (F1.5). -/
theorem exists_connected (I : StepStatements K' R) (hn : 2 ≤ n) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) (ha : ¬ DataKeys.IsEmpty (δ := δ) a) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hca : DataKeys.free (δ := δ) a) :
    ∃ D : ClassData δ, StepData R stdRho 𝒟 a D :=
  let ⟨D, hD, _⟩ := exists_connected_of_class I hn hc h ha hR hca (ebClass R) id (hasCutoffs_ebClass R) (hasFamilies_ebClass_dbarJ hn δ R hR) (exists_collar_all I hc h)
  ⟨D, hD⟩

/-- **The induction step** from the statements of `InductionStatements.lean`. -/
theorem inductionStep (I : StepStatements K' R) (hn : 2 ≤ n) (hc : ModuliCompact δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (ha : ¬ DataKeys.IsEmpty (δ := δ) a) : InductionStep R stdRho a := fun 𝒟 h0 h1 => by
  have h : EarlierGood R stdRho 𝒟 a := ⟨h0, h1⟩
  by_cases hca : DataKeys.free (δ := δ) a
  · obtain ⟨D, hD⟩ := exists_connected I hn hc h ha hR hca
    exact ⟨D, hD.isGood hc h ha⟩
  · obtain ⟨D, hD⟩ := exists_not_connected I hn hc h ha hR hca
    exact ⟨D, hD.isGood hc h ha⟩

/-- **Consistent perturbations** from the statements of `InductionStatements.lean`, for the straightening `stdRho`. -/
theorem exists_consistentPerturbation_of_statements (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (I : StepStatements (BClass H) R) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ :=
  exists_consistentPerturbation hn hc R hR fun _ ha => inductionStep I hn hc hR ha

end SFT
