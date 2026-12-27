import SFT.Invariance.FacePath
import SFT.Invariance.HasFloorsShift

/-!
# The germ of variations at the points of a path in a face

Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), Lectures 8.1 and 14; Hofer–Wysocki–Zehnder, Polyfold and Fredholm Theory (2021), §13.5. Let `g(u)` be the variations with `r = 0` of an object `x`, together with the parts `g_b(u)`, in a system of compatible charts, and `u₀` a smooth variation for which the map on the trivial cylinders is the one of `x`.

* `VarGerm.partShift`, **`FaceSetup.partShift`**: the germ seen from `x' = g(u₀)` is compatible with the section `∂̄_J̃`, and the restrictions to the parts and the values on the trivial cylinders are together injective at `x'`.
* **`FaceSetup.pathGerm`**: this holds at every point of the path of `FacePath.lean`, which opens the nodes of the floors.
* **`FaceSetup.outAt_eq_zero_iff`**, `FaceSetup.outAt_not_inward`, `FaceSetup.dgb_eq_zero`: the linear form `-r` at `x'`; the condition on `u₀` holds along the path (`OpenPath.center_add_mem`).
* `FaceSetup.hasFloors`, **`FaceSetup.hasFloors_path`**: if the parts are the floors, they are the floors along the whole domain, also seen from the points of the path.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

section ChartForm

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {W : Type*} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- A linear form in a chart, for an equal chart. -/
def chartForm {c c' : StrongBundleChart PX P} (h : c = c') (l : c'.φ.model.E 0 →L[ℝ] ℝ) : c.φ.model.E 0 →L[ℝ] ℝ := Eq.rec (motive := fun c _ => c.φ.model.E 0 →L[ℝ] ℝ) l h.symm

theorem chartForm_apply {c c' : StrongBundleChart PX P} (h : c = c') (l : c'.φ.model.E 0 →L[ℝ] ℝ) {t : c.φ.model.E 0} {p : c'.φ.model.E 0} (hp : HEq t p) : chartForm h l t = l p := by
  subst h
  obtain rfl := eq_of_heq hp
  rfl

end ChartForm

/-- A condition `P` on the forms before gluing which implies that the form over `y` vanishes on the trivial cylinders. -/
theorem TrivAt.vanishes_of {X : ChartData δ} {h1 : X.IsFull} {h2 : 𝒞 X} {K : X.CRData} {x : a.S.A.Obj} (t : TrivAt a (⟨X, h1, h2, K⟩ : CRChart δ 𝒞) x) {y : a.S.A.Obj} {P : X.Fm 0 → Prop}
    (h : ∀ ξ : X.Fm.levelSub (K.model.fib (t.toTriv.pt y)) 0, P ξ.1 → ∀ z, (X.glued (t.toTriv.pt y).1 (t.toTriv.pt y).2).data.IsTrivialCyl z → (K.fibreEquiv₀ (t.toTriv.pt y) (m := 0) (Nat.zero_le 1) ξ).1 z = 0)
    (hy : y ∈ t.V) (w : a.S.A.P ⁻¹' {y}) (hw : P (t.toTriv.chart w.1).2) : VanishesOnCyl (Forms.up _ (t.toTriv.form y w)) := by
  obtain ⟨h5, h6⟩ := t.toTriv.exists_form_eq_fibre hy w
  exact fun z hz => (congrArg (fun e : (t.toTriv.bld y).mu δ 0 => e.1 z) h6).trans (h ⟨_, h5⟩ hw z hz)

/-- A vector over `y` is `0` if its form vanishes on the trivial cylinders and its restrictions to the parts are `0`, and every piece occurs. -/
theorem eq_zero_of_parts [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {B : Type} {xb : B → a.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))} {Z : Type} {W : Z → ScBanach} {𝔤 : VarGerm a.S.A x xb W} {u : 𝔤.V 0}
    {y : a.S.A.Obj} {y' : B → a.S.A.Obj} (hV : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) (hv : VanishesOnCyl (Forms.up _ (T.form y w))) (hs : ∀ c, ∃ b, RestrictsTo T (Tb b) y (y' b) c fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) (hmb : ∀ b, y' b ∈ (𝔤.cb b).φ.source)
    (hb : ∀ b, 𝔤.n b u (𝔤.c w.1).2 = 0) : w = 0 := by
  have h1 : ∀ c : (T.bld y).floorPieces, ∀ z ∈ pieceSet c, (T.form y w).1 z = 0 := fun c z hc => Exists.elim (hs c) fun b h => h.form_eq_zero_of_chart (hmb b) (hb b) hc
  have h2 : T.form y w = 0 := Building.eq_zero_of_pieces hv h1
  exact T.form_injective hV (h2.trans (map_zero _).symm)

/-- **The shift of a germ as a `PartGerm`**, from the properties of the germ at `u₀`. -/
def _root_.Polyfold.SBLocalization.VarGerm.partShift {A : SEP} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Z : Type} {W : Z → ScBanach} (𝔤 : VarGerm A x xb W) {u₀ : 𝔤.V 0} (hu : u₀ ∈ 𝔤.U) (h₀ : u₀ ∈ 𝔤.V.smooth) {x' : A.X.PObj.Level 1} {xb' : B → A.X.PObj.Level 1}
    (hx : A.X.PObj.levelVal 1 x' = 𝔤.pt u₀) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb' b) = 𝔤.ptb b u₀) (hr : ∀ (v : 𝔤.V 0) (k : ℕ) (W : ScBanach) (T : ScIso 𝔤.c.φ.model.E ((ScBanach.const (Fin k → ℝ)).prod W)), 𝔤.c.φ.model.C = T 0 ⁻¹' quadrant k W 0 → scDeriv {u | u₀ + u ∈ 𝔤.U} (fun u => 𝔤.g (u₀ + u)) 0 v ∈ minimalSubspaceWith T (𝔤.c.φ (A.X.PObj.levelVal 1 x')))
    (n_fib : ∀ b (w : A.P ⁻¹' {A.X.PObj.levelVal 1 x'}), ∃ w' : A.P ⁻¹' {A.X.PObj.levelVal 1 (xb' b)}, ((𝔤.cb b) w'.1).2 = 𝔤.n b u₀ (𝔤.c w.1).2)
    (n_f : ∀ b, ∀ u ∈ 𝔤.U, 𝔤.n b u (𝔤.c.principal f (𝔤.g u)) = (𝔤.cb b).principal f (𝔤.gb b u)) (inj : ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x'}, (∀ b, 𝔤.n b u₀ (𝔤.c w.1).2 = 0) → (∀ y, 𝔤.nY y u₀ (𝔤.c w.1).2 = 0) → w = 0) : PartGerm A f x' xb' W where
  toVarGerm := 𝔤.shift hu h₀ hx hxb hr
  n_fib b w := by
    obtain ⟨w', h⟩ := n_fib b w
    exact ⟨w', h.trans (congrArg (fun u => 𝔤.n b u (𝔤.c w.1).2) (add_zero u₀)).symm⟩
  n_f b u hv := n_f b (u₀ + (show 𝔤.V 0 from u)) hv
  inj w hb hy := inj w (fun b => (congrArg (fun u => 𝔤.n b u (𝔤.c w.1).2) (add_zero u₀)).symm.trans (hb b)) fun y => (congrArg (fun u => 𝔤.nY y u (𝔤.c w.1).2) (add_zero u₀)).symm.trans (hy y)

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

/-- A vector whose values under the `Λ_z` are `0` has a form which vanishes on the trivial cylinders. -/
theorem vanishes_of_values {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (hΛ : F.CylInj Λ) {y : a.S.A.Obj} (hy : y ∈ F.T.V) (hr : ∀ m, (F.T.pt y).1.1.1 m = 0)
    (ha : SameAreas (F.D.𝓕.agrees_parO (F.T.pt y).1) H F.B.u (F.X.glued (F.T.pt y).1 (F.T.pt y).2).data.u)
    (hu : ∀ ζ, F.B.IsTrivialCyl ζ → ζ ∉ (endSystem δ F.X.hB).pts → (F.X.glued (F.T.pt y).1 (F.T.pt y).2).data.u (ChartData.pr (X := F.X) (F.T.pt y).1 ζ) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center ζ))
    (w : a.S.A.P ⁻¹' {y}) (h : ∀ z, Λ z (F.T.chart w.1).2 = 0) : VanishesOnCyl (Forms.up _ (F.T.form y w)) := by
  have key : ∀ q : F.X.O, (∀ m, q.1.1.1 m = 0) → SameAreas (F.D.𝓕.agrees_parO q.1) H F.B.u (F.X.glued q.1 q.2).data.u →
      (∀ ζ, F.B.IsTrivialCyl ζ → ζ ∉ (endSystem δ F.X.hB).pts → (F.X.glued q.1 q.2).data.u (ChartData.pr (X := F.X) q.1 ζ) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center ζ)) →
      ∀ ξ : F.X.Fm.levelSub (F.K.model.fib q) 0, (∀ z, Λ z ξ.1 = 0) → ∀ z, (F.X.glued q.1 q.2).data.IsTrivialCyl z → (F.K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 z = 0 := fun q hr ha hu ξ h z hz => by
    obtain ⟨ζ, hζ, rfl⟩ := F.X.exists_pr q.1 z
    exact hΛ q hr hu ξ h ζ (ChartData.trivial_of_pr (X := F.X) q.2 ha hζ hz)
  exact F.t.vanishes_of (P := fun ξ => ∀ z, Λ z ξ = 0) (key (F.T.pt y) hr ha hu) hy w h

/-- The same at the objects of the germ. -/
theorem vanishes_germ (hΛ : F.CylInj Λ) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (hcyl : ∀ y, F.B.IsTrivialCyl y → y ∉ (endSystem δ F.X.hB).pts → (F.X.glued (F.X.var u₀) (G.var_mem hu)).data.u (ChartData.pr (X := F.X) (F.X.var u₀) y) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center y))
    {y : a.S.A.Obj} (hy : y = (F.germ G Λ).pt u₀) (w : a.S.A.P ⁻¹' {y}) (h : ∀ z, Λ z (F.T.chart w.1).2 = 0) : VanishesOnCyl (Forms.up _ (F.T.form y w)) := by
  subst hy
  have h3 : ∀ q : F.X.O, q.1 = F.X.var u₀ → ∀ y, F.B.IsTrivialCyl y → y ∉ (endSystem δ F.X.hB).pts → (F.X.glued q.1 q.2).data.u (ChartData.pr (X := F.X) q.1 y) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center y) := by
    rintro ⟨q, hq⟩ (rfl : q = _)
    exact hcyl
  exact vanishes_of_values hΛ (pt_mem G Λ hu) (pt_r G Λ hu) (areas_germ G Λ hu) (h3 _ (pt_pt G Λ hu)) w h

section Shift

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition]

/-- The restriction to a part, for the germ at the variation `u`, over the objects `y`, `y'`. -/
def RestrAt (u : F.X.Var 0) (b : 𝒥) (y y' : a.S.A.Obj) (c : (F.T.bld y).floorPieces) : Prop :=
  RestrictsTo F.T (F.Tb b) y y' c fun w w' => (((F.germ G Λ).cb b) w').2 = (F.germ G Λ).n b u ((F.germ G Λ).c w).2

variable (hP : F.HasParts) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀) {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀)
include hP hu hx hxb

/-- **The restrictions to the parts at `x' = g(u₀)`**: every piece occurs. -/
theorem exists_pieces_shift : ∃ e : 𝒥 ≃ (F.T.bld (a.S.A.X.PObj.levelVal 1 x')).floorPieces, ∀ b, RestrAt G Λ u₀ b (a.S.A.X.PObj.levelVal 1 x') (a.S.A.X.PObj.levelVal 1 (xb' b)) (e b) := by
  have key : ∀ (y : a.S.A.Obj) (y' : 𝒥 → a.S.A.Obj), y = (F.germ G Λ).pt u₀ → (∀ b, y' b = (F.germ G Λ).ptb b u₀) → ∃ e : 𝒥 ≃ (F.T.bld y).floorPieces, ∀ b, RestrAt G Λ u₀ b y (y' b) (e b) := by
    rintro _ y' rfl hy
    obtain rfl : y' = fun b => (F.germ G Λ).ptb b u₀ := funext hy
    obtain ⟨e, -, he⟩ := exists_pieces G Λ hP hu
    exact ⟨e, he⟩
  exact key _ _ hx hxb

theorem n_fib_shift (b : 𝒥) (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x'}) :
    ∃ w' : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (xb' b)}, (((F.germ G Λ).cb b) w'.1).2 = (F.germ G Λ).n b u₀ ((F.germ G Λ).c w.1).2 := by
  obtain ⟨e, he⟩ := exists_pieces_shift G Λ hP hu hx hxb
  obtain ⟨f, hf⟩ := he b
  obtain ⟨w', h1, -⟩ := hf w
  exact ⟨w', h1⟩

omit hP hxb in
/-- The point of the chart over `x'`. -/
theorem pt_shift : (F.T.pt (a.S.A.X.PObj.levelVal 1 x')).1 = F.X.var u₀ := (congrArg (fun y => (F.T.pt y).1) hx).trans (pt_pt G Λ hu)

/-- **The restrictions to the parts and the values under the `Λ_z` are together injective at `x' = g(u₀)`**, if the map on the trivial cylinders is the one at the centre. -/
theorem inj_shift (hΛ : F.CylInj Λ) (hcyl : ∀ y, F.B.IsTrivialCyl y → y ∉ (endSystem δ F.X.hB).pts → (F.X.glued (F.X.var u₀) (G.var_mem hu)).data.u (ChartData.pr (X := F.X) (F.X.var u₀) y) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center y))
    (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x'}) (hb : ∀ b, (F.germ G Λ).n b u₀ ((F.germ G Λ).c w.1).2 = 0) (hy : ∀ z, Λ z (F.T.chart w.1).2 = 0) : w = 0 := by
  obtain ⟨e, he⟩ := exists_pieces_shift G Λ hP hu hx hxb
  have hV : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.V := hx ▸ pt_mem G Λ hu
  have hVb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) ∈ ((F.germ G Λ).cb b).φ.source := fun b => hxb b ▸ ((F.germ G Λ).cb b).φ.symm_mapsTo ((F.germ G Λ).maps_gb b hu)
  exact eq_zero_of_parts (𝔤 := F.germ G Λ) hV w (vanishes_germ G Λ hΛ hu hcyl hx w hy) (fun c => ⟨e.symm c, by have h := he (e.symm c); rwa [e.apply_symm_apply] at h⟩) hVb hb

omit hP hx hxb in
/-- **The restrictions to the parts carry `∂̄_J̃` to `∂̄_J̃`** along the shifted germ. -/
theorem n_f_shift (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (b : 𝒥) :
    (F.germ G Λ).n b u₀ ((F.germ G Λ).c.principal a.F ((F.germ G Λ).g u₀)) = ((F.germ G Λ).cb b).principal a.F ((F.germ G Λ).gb b u₀) := by
  obtain ⟨c, -, h⟩ := restrictsTo_germ G Λ hP b hu
  exact (h.section_rel ha hF (pt_mem G Λ hu) (ptb_mem G Λ b hu)).symm

end Shift

/-- **The germ of variations at `x' = g(u₀)`, compatible with the section.** -/
def partShift [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.CylInj Λ) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth)
    (hcyl : ∀ y, F.B.IsTrivialCyl y → y ∉ (endSystem δ F.X.hB).pts → (F.X.glued (F.X.var u₀) (G.var_mem hu)).data.u (ChartData.pr (X := F.X) (F.X.var u₀) y) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center y))
    {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀) (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀) :
    PartGerm a.S.A a.F x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι :=
  (F.germ G Λ).partShift hu h₀ hx hxb (fun v k W T' hT' => G.reduced_shift hu h₀ v k W T' hT' _) (n_fib_shift G Λ hP hu hx hxb) (fun b _ hv => n_f_shift G Λ hv hP ha hF b) (inj_shift G Λ hP hu hx hxb hΛ hcyl)

theorem toVarGerm_partShift [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.CylInj Λ) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hcyl)
    {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀) (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀) :
    (partShift G Λ hP ha hF hΛ hu h₀ hcyl hx hxb).toVarGerm = F.germShift G Λ hu h₀ hx hxb := rfl

/-! ## The points of the path -/

variable (γ : F.X.OpenPath U)

omit [Fintype 𝒥] in
/-- The map on the trivial cylinders is along the path the one at the centre. -/
theorem u_path (t : ℝ) (hp : F.X.var (γ.u t) ∈ F.X.O) (y : (NodedSurface.sigma F.Y).S) (ht : F.B.IsTrivialCyl y) (hy : y ∉ (endSystem δ F.X.hB).pts) :
    (F.X.glued (F.X.var (γ.u t)) hp).data.u (ChartData.pr (X := F.X) (F.X.var (γ.u t)) y) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center y) :=
  u_cyl F.K.toFormData hp F.X.center_mem (F.X.var_r _) center_r ht hy (γ.mapOf_var_u t ht fun h => hy ((mem_pts_iff F.X.hB).2 (Or.inl h)))

theorem pathPt_mem_smooth (q : Fin 1 → ℝ) : pathPt G γ Λ q ∈ a.S.A.X.PObj.smoothSet := by
  have h1 := (F.germ G Λ).maps_g (γ.u_mem (q 0))
  refine (a.S.A.X.PObj.mem_smoothSet_iff F.T.chart.isChart (F.T.chart.φ.symm_mapsTo h1)).2 ?_
  have h2 : F.T.chart.φ (F.T.chart.φ.symm (F.X.var (γ.u (q 0)))) = F.X.var (γ.u (q 0)) := F.T.chart.φ.apply_symm_apply h1
  change F.T.chart.φ (F.T.chart.φ.symm (F.X.var (γ.u (q 0)))) ∈ F.X.Sp.smooth
  rw [h2, γ.var_u]
  exact Submodule.add_mem _ (F.X.center_smooth F.smooth_center) (ins_smooth (γ.u_smooth F.smooth_v₀ _))

theorem pathPtb_mem_smooth (b : 𝒥) (q : Fin 1 → ℝ) : pathPtb G γ Λ b q ∈ a.S.A.X.PObj.smoothSet := by
  have h1 := (F.germ G Λ).maps_gb b (γ.u_mem (q 0))
  refine (a.S.A.X.PObj.mem_smoothSet_iff (F.Tb b).chart.isChart ((F.Tb b).chart.φ.symm_mapsTo h1)).2 ?_
  have h2 : (F.Tb b).chart.φ ((F.Tb b).chart.φ.symm (F.gb b (γ.u (q 0)))) = F.gb b (γ.u (q 0)) := (F.Tb b).chart.φ.apply_symm_apply h1
  change (F.Tb b).chart.φ ((F.Tb b).chart.φ.symm (F.gb b (γ.u (q 0)))) ∈ (F.Xb b).Sp.smooth
  rw [h2]
  exact (G.smooth_gb b).mem_smooth (γ.u_mem (q 0)) (γ.u_smooth F.smooth_v₀ _)

/-- The object of the path at the time `q`, on the level 1. -/
theorem exists_pathPt_level (q : Fin 1 → ℝ) : ∃ x' : a.S.A.X.PObj.Level 1, a.S.A.X.PObj.levelVal 1 x' = pathPt G γ Λ q := ⟨⟨_, smoothSet_subset_levelSet 1 (pathPt_mem_smooth G Λ γ q)⟩, rfl⟩

theorem exists_pathPtb_level (q : Fin 1 → ℝ) : ∃ xb' : 𝒥 → a.S.A.X.PObj.Level 1, ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = pathPtb G γ Λ b q :=
  ⟨fun b => ⟨_, smoothSet_subset_levelSet 1 (pathPtb_mem_smooth G Λ γ b q)⟩, fun _ => rfl⟩

/-- **The germ of variations at the point `q` of the path**, compatible with the section. -/
def pathGerm [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.CylInj Λ) (q : Fin 1 → ℝ)
    {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = pathPt G γ Λ q) (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = pathPtb G γ Λ b q) : PartGerm a.S.A a.F x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι :=
  partShift G Λ hP ha hF hΛ (γ.u_mem (q 0)) (γ.u_smooth F.smooth_v₀ _) (u_path γ (q 0) _) hx hxb

/-- The germ at the point `q` of the path is the germ of the system of charts, seen from this point. -/
theorem toVarGerm_pathGerm [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.CylInj Λ) (q : Fin 1 → ℝ)
    {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = pathPt G γ Λ q) (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = pathPtb G γ Λ b q) :
    (pathGerm G Λ γ hP ha hF hΛ q hx hxb).toVarGerm = F.germShift G Λ (γ.u_mem (q 0)) (γ.u_smooth F.smooth_v₀ _) hx hxb := rfl

end FaceSetup

/-! ## The linear form `-r` at the points of the path -/

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} {hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀} {hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
  {𝔥 : VarGerm a.S.A x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet)

include e in
theorem chart_eq_of_germ : 𝔥.c = F.T.chart := congrArg VarGerm.c e

/-- **The linear form `-r` on the tangent space at `x' = g(u₀)`**, for the germ at this point. It is the same functional of the chart for all `u₀` (`outAt_apply`). -/
def outAt : ↥(𝔥.point hys).T →L[ℝ] ℝ := (chartForm (chart_eq_of_germ G Λ e) (F.outL : F.X.Sp 0 →L[ℝ] ℝ)).comp (𝔥.point hys).T.subtypeL

/-- The value on a vector whose coordinates in the chart are `p`. -/
theorem outAt_apply (t : ↥(𝔥.point hys).T) {p : F.X.Sp 0} (hp : HEq t.1 p) : outAt G Λ e hys t = F.outL p := chartForm_apply (chart_eq_of_germ G Λ e) (F.outL : F.X.Sp 0 →L[ℝ] ℝ) hp

/-- **It is zero exactly on the range of `Dg`**, for a building with two floors. -/
theorem outAt_eq_zero_iff (hO : F.X.center + F.X.ins 0 u₀ ∈ F.X.O) (h1 : F.B.top = 1) (t : ↥(𝔥.point hys).T) : outAt G Λ e hys t = 0 ↔ ∃ v, 𝔥.dg hys v = t := by
  subst e
  exact outL_eq_zero_iff_dg G Λ hu h₀ hO hx h1 hxb hys t

/-- **It is not positive on the inward vectors.** -/
theorem outAt_not_inward (hO : F.X.center + F.X.ins 0 u₀ ∈ F.X.O) (α : a.S.A.X.PObj.tangentFiber x') (t : ↥(𝔥.point hys).T) (ht : t.1 = chartVec 𝔥.c.isChart α.1) (h : 0 < outAt G Λ e hys t) : ¬ a.S.A.X.PObj.IsInwardVec (a.S.A.X.PObj.levelVal 1 x') α.1 := by
  subst e
  exact not_isInwardVec G Λ hu hO hx α ht h

include e in
/-- **The variations of the parts vanish to first order where `Dg` does.** -/
theorem dgb_eq_zero (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) ∈ a.S.A.X.PObj.smoothSet) (v : 𝔥.V 0) (h : 𝔥.dg hys v = 0) (b : 𝒥) : 𝔥.dgb hyb b v = 0 := by
  subst e
  exact dgb_eq_zero_of_dg G Λ hu h₀ hx hxb hys hyb v h b

end FaceSetup

/-! ## The floors as parts -/

namespace FaceSetup

variable {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

/-- **If the parts of the system are the floors, the part `b` is the floor `i(b)` along the whole domain of the germ.** -/
theorem hasFloors : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    F.HasParts → F.VanishCond Λ → HasFloors F.T F.Tb (F.germ G Λ) fun b => (F.𝔓.i b).1 := by
  classical
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro hP hΛ
  constructor
  · intro u hu b
    obtain ⟨c, hc, h⟩ := restrictsTo_germ G Λ hP b hu
    exact restrictsToFloor_of_restrictsTo c (F.pieceFloor_eq _ (pt_r G Λ hu) hc) h
  · exact fun u hu w hw z => value_germ hΛ (pt_mem G Λ hu) (pt_r G Λ hu) (areas_germ G Λ hu) w hw z

/-- **The parts are the floors also for the germ at the points of the path** (`toVarGerm_pathGerm`). -/
theorem hasFloors_path (γ : F.X.OpenPath U) (hf : HasFloors F.T F.Tb (F.germ G Λ) fun b => (F.𝔓.i b).1) (q : Fin 1 → ℝ)
    {x' : R.S.A.X.PObj.Level 1} {xb' : 𝒥 → R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x' = pathPt G γ Λ q) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = pathPtb G γ Λ b q)
    (hV : R.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hVb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ (F.Tb b).V) :
    HasFloors (F.T.move hV) (fun b => (F.Tb b).move (hVb b)) (F.germShift G Λ (γ.u_mem (q 0)) (γ.u_smooth F.smooth_v₀ _) hx hxb) fun b => (F.𝔓.i b).1 :=
  hf.shift (γ.u_mem (q 0)) (γ.u_smooth F.smooth_v₀ _) hx hxb _ hV hVb

end FaceSetup

end SFT
