import SFT.Orientation.FloorCoordValue
import SFT.Orientation.GermCurveFactor
import SFT.Orientation.PointRead
import SFT.Orientation.GermRelatedAt
import SFT.Orientation.FloorIsoOwn

/-!
# The values of the vectors of the fibres at a building and at its floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* `CentreSetup.IsUnitAt`: an isomorphism of the buildings at the centres of two charts is the identity of the object at which both charts are centred.
* **`CentreSetup.IsUnitAt.value`**: the values of one vector of the fibre at an object in two charts which are centred there are the coordinates of the same vector of `ℝ × TQ`.
* **`FaceSetup.value_part`**: the same for a vector of the fibre at a building and its restriction to a part, read in a chart centred at the object of the part.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndBundle EndSystem.Partition ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q}

attribute [local instance] fintypeFreeX

/-! ## 1. The values in two charts at the same object -/

section Centre

variable {X X' : ChartData δ}

/-- The values of a form of the fibre at the centre, in the coordinates of the chart, are those of the form of the building. -/
theorem ChartData.evF_centre (D : X.CRData) (k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) :
    evF 0 y k.1 v = embC X.L.emb J.Jtilde (X.B.u y) ((D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k).1 (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v)) := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h6 := D.fibreEquiv_apply ⟨X.center, X.center_mem⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) k (mid_centre X y hy) v
  rw [← u_centre X hyp]
  exact (congrArg (evF 0 y k.1) (SFT.Perturbation.Change.chP_center y v).symm).trans h6.symm

/-- **The values of two forms which correspond to each other under an isomorphism `Φ₀` of the centres**: at a point `y` they are the coordinates of one vector `(r, w)` of `ℝ × T_{u(y)}Q`. -/
theorem ChartData.exists_value_act [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)] {𝒜' : Ambient J (emC X'.L)} {h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u} {C' : SecCoord X' 𝒜' h'} (Fc' : FibreChange C') (D : X.CRData) (D' : X'.CRData)
    (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)) (k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) (k' : X'.Fm.levelSub (D'.model.fib ⟨X'.center, X'.center_mem⟩) 0)
    (hk : D'.fibreEquiv₀ ⟨X'.center, X'.center_mem⟩ (m := 0) (Nat.zero_le 1) k' = Φ₀.act 0 (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k)) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) :
    ∃ w : ℝ × E, evF 0 y k.1 v = embC X.L.emb J.Jtilde (X.B.u y) w ∧ evM 𝒜' h' ((isoAt Φ₀).φ.φ y) (Fc'.A X'.center k'.1) ((isoAt Φ₀).φ.D y v) = (w.1, tanMap E (emC X'.L) (X'.B.u ((isoAt Φ₀).φ.φ y)) w.2) := by
  have h1 := Building.Iso.act_apply_φ (d := δ) (m := 0) Φ₀ (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k) (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v)
  have h2 := value_centre (𝒜 := 𝒜') (h := h') Fc' D' k' (fun h1 => hy (((compatOn_iso (isoAt Φ₀)).pts y).2 h1)) ((isoAt Φ₀).φ.D y v)
  rw [hk, D_isoAt, pr_isoAt] at h2
  exact ⟨_, evF_centre D k hy v, h2.trans (congrArg (fun w : ℝ × E => ((w.1, tanMap E (emC X'.L) (X'.B.u ((isoAt Φ₀).φ.φ y)) w.2) : ℝ × (Fin X'.N → ℝ))) h1)⟩

end Centre

section Value

variable {y₀ : a.S.A.Obj} {hys : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hys) (T₀ : ChartTriv a y₀)

/-- **`Φ₀` is the identity of `y₀`**, read in the charts `T₀` and `S`, which are both centred at `y₀`. -/
def CentreSetup.IsUnitAt (Φ₀ : Building.Iso (T₀.i.X.glued T₀.i.X.center T₀.i.X.center_mem) (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem)) : Prop :=
  transOf T₀.i.full S.T.i.full (T₀.ψ y₀) (S.T.ψ y₀) (ChartTriv.morIso (T := T₀) (T' := S.T) (a.S.A.X.unit y₀) (a.S.A.X.src_unit y₀) (a.S.A.X.tgt_unit y₀) T₀.mem S.T.mem) = transOf T₀.i.full S.T.i.full ⟨⟨T₀.i.X.center, T₀.i.X.center_mem⟩⟩ ⟨⟨S.T.i.X.center, S.T.i.X.center_mem⟩⟩ Φ₀

theorem CentreSetup.exists_isUnitAt (hc : (T₀.pt y₀).1 = T₀.i.X.center) : ∃ Φ₀, S.IsUnitAt T₀ Φ₀ :=
  exists_eq_transOf (b := transOf T₀.i.full S.T.i.full (T₀.ψ y₀) (S.T.ψ y₀) (ChartTriv.morIso (T := T₀) (T' := S.T) (a.S.A.X.unit y₀) (a.S.A.X.src_unit y₀) (a.S.A.X.tgt_unit y₀) T₀.mem S.T.mem)) (p := ⟨⟨T₀.i.X.center, T₀.i.X.center_mem⟩⟩) (p' := ⟨⟨S.T.i.X.center, S.T.i.X.center_mem⟩⟩)
    (ULift.down_injective (Subtype.ext hc)) (ULift.down_injective (Subtype.ext S.centred))

variable {S T₀} {Φ₀ : Building.Iso (T₀.i.X.glued T₀.i.X.center T₀.i.X.center_mem) (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem)}

/-- `transferK` is the action of the isomorphism of the unit. -/
theorem CentreSetup.IsUnitAt.act (h : S.IsUnitAt T₀ Φ₀) (k : ↥(T₀.centrePt T₀.mem hys).K) :
    ∃ (h1 : (show T₀.i.X.Fm 0 from (k.1 : (T₀.centrePt T₀.mem hys).c.F 0)) ∈ T₀.i.X.Fm.levelSub (T₀.i.D.model.fib ⟨T₀.i.X.center, T₀.i.X.center_mem⟩) 0)
      (h2 : S.val ((T₀.centrePt T₀.mem hys).transferK (S.T.centrePt S.T.mem hys) k) ∈ S.T.i.X.Fm.levelSub (S.T.i.D.model.fib ⟨S.T.i.X.center, S.T.i.X.center_mem⟩) 0),
      S.T.i.D.fibreEquiv₀ ⟨S.T.i.X.center, S.T.i.X.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨_, h2⟩ = Φ₀.act 0 (T₀.i.D.fibreEquiv₀ ⟨T₀.i.X.center, T₀.i.X.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨_, h1⟩) := by
  let p₁ := T₀.centrePt T₀.mem hys
  let p₂ := S.T.centrePt S.T.mem hys
  let ξ : T₀.i.X.Fm 0 := (k.1 : p₁.c.F 0)
  let ξ' : S.T.i.X.Fm 0 := ((p₁.transferK p₂ k).1 : p₂.c.F 0)
  have m1 : ξ ∈ T₀.i.X.Fm.levelSub (T₀.i.D.model.fib (T₀.ψ y₀).down) 0 := T₀.mem_fib_pt T₀.mem hys k
  have m2 : ξ' ∈ S.T.i.X.Fm.levelSub (S.T.i.D.model.fib (S.T.ψ y₀).down) 0 := S.T.mem_fib_pt S.T.mem hys (p₁.transferK p₂ k)
  have e2 : ((crossK a.S.A.E (a.S.A.X.unit y₀) (a.S.A.X.src_unit y₀) (a.S.A.X.tgt_unit y₀) hys hys p₁ p₂ k).1 : p₂.c.F 0) = ξ' := crossK_unit a.S.A.E (a.S.A.X.src_unit y₀) (a.S.A.X.tgt_unit y₀) hys p₁ p₂ k
  have h1 := ChartTriv.crossK_eq_morIso' (T := T₀) (T' := S.T) (a.S.A.X.src_unit y₀) (a.S.A.X.tgt_unit y₀) S.T.mem hys hys k ξ m1 rfl ξ' m2 e2
  exact act_centre (hX := T₀.i.full) (hX' := S.T.i.full) (p := T₀.ψ y₀) (p' := S.T.ψ y₀) T₀.i.D S.T.i.D h m1 m2 h1

set_option maxHeartbeats 1600000 in
/-- **The values of a vector `k` of the fibre at `y₀` in the two charts**: at the point `y` they are the coordinates of one vector `(r, w)` of `ℝ × T_{u(y)}Q`. -/
theorem CentreSetup.IsUnitAt.value [IsEmpty (Fin T₀.i.X.B.top)] [IsEmpty (FloorNode T₀.i.X.B)] [IsEmpty (IfacePair T₀.i.X.B)] (h : S.IsUnitAt T₀ Φ₀) (k : ↥(T₀.centrePt T₀.mem hys).K) {y : T₀.i.X.Srf.S} (hy : y ∉ (endSystem δ T₀.i.X.hB).pts) (v : E2) :
    ∃ w : ℝ × E, evF 0 y (show T₀.i.X.Fm 0 from (k.1 : (T₀.centrePt T₀.mem hys).c.F 0)) v = embC T₀.i.X.L.emb J.Jtilde (T₀.i.X.B.u y) w ∧
      evM S.𝒜 S.h ((isoAt Φ₀).φ.φ y) (S.M.fibre ((T₀.centrePt T₀.mem hys).transferK (S.T.centrePt S.T.mem hys) k)) ((isoAt Φ₀).φ.D y v) = (w.1, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u ((isoAt Φ₀).φ.φ y)) w.2) := by
  obtain ⟨m1, m2, h1⟩ := h.act k
  obtain ⟨w, e1, e2⟩ := ChartData.exists_value_act S.Fc T₀.i.D S.T.i.D Φ₀ ⟨_, m1⟩ ⟨_, m2⟩ h1 hy v
  exact ⟨w, e1, (congrArg (fun ζ => evM S.𝒜 S.h ((isoAt Φ₀).φ.φ y) ζ ((isoAt Φ₀).φ.D y v)) ((S.M.fibre_apply _).trans (DFunLike.congr_fun S.A_cen _))).trans e2⟩

end Value

/-! ## 2. The building and one of its floors -/

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} (b : 𝒥) {hyb : a.S.A.X.PObj.levelVal 1 (F.xb b) ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hyb)
  {Φ₀ : Building.Iso ((F.Tb b).i.X.glued (F.Tb b).i.X.center (F.Tb b).i.X.center_mem) (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem)}
  {𝒜 : Ambient J (emC F.T.i.X.L)} {h : (endSystem δ F.T.i.X.hB).IsSmoothCylMap J.Jtilde F.T.i.X.B.a F.T.i.X.B.u} {C : SecCoord F.T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (F.T.i.X.Sp 0)} {𝒰 : Set ((KSrc F.T.i.X 𝒜 h) 0)}
  (Fch : FaceChart C Fc F.T.i.D 𝒱₀ 𝒰) (hV : ∀ p : F.T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ F.T.V') (hc : (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = F.T.i.X.center) [IsEmpty (FloorNode F.T.i.X.B)]

set_option maxHeartbeats 1600000 in
/-- **The values of a vector `k` of the fibre at the building and of its restriction `k_b` to the part `b`**, read in the chart `S` centred at the object of the part: at the point `y` of the part they are the coordinates of one vector `(r, w)` of `ℝ × T_{u(y)}Q`. -/
theorem value_part [IsEmpty (Fin (F.Tb b).i.X.B.top)] [IsEmpty (FloorNode (F.Tb b).i.X.B)] [IsEmpty (IfacePair (F.Tb b).i.X.B)] (hΦ : S.IsUnitAt (F.Tb b) Φ₀) (k : ↥(F.T.centrePt F.T.mem hys).K) (kb : ↥((F.Tb b).centrePt (F.Tb b).mem hyb).K)
    (hk : (show (F.Xb b).Fm 0 from (kb.1 : ((F.Tb b).centrePt (F.Tb b).mem hyb).c.F 0)) = F.resb b 0 (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)))
    {y : (F.Xb b).Srf.S} (hy : y ∉ (endSystem δ (F.Xb b).hB).pts) (hy' : F.𝔓.e b y ∉ (endSystem δ F.X.hB).pts) (v : E2) :
    ∃ w : ℝ × E, evM 𝒜 h (F.𝔓.e b y) (ChartTriv.fibX Fch hV hc hys k) (tm _ _ (F.𝔓.e b) y v) = (w.1, tanMap E (emC F.X.L) (F.X.B.u (F.𝔓.e b y)) w.2) ∧
      evM S.𝒜 S.h ((isoAt Φ₀).φ.φ y) (S.M.fibre (((F.Tb b).centrePt (F.Tb b).mem hyb).transferK (S.T.centrePt S.T.mem hyb) kb)) ((isoAt Φ₀).φ.D y v) = (w.1, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u ((isoAt Φ₀).φ.φ y)) w.2) := by
  refine Exists.elim (CentreSetup.IsUnitAt.value (S := S) (T₀ := F.Tb b) hΦ kb (y := y) hy v) fun w e => ⟨w, ?_, e.2⟩
  have e1 := e.1
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN F.X.N) F.X.L.emb := F.T.i.D.proper.contMDiff.mdifferentiable (by simp)
  have h1 := ChartTriv.evM_fibX Fch hV hc hys k hy' (tm _ _ (F.𝔓.e b) y v)
  have h2 : evF 0 y (F.resb b 0 (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0))) v = evF 0 (F.𝔓.e b y) (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) (tm _ _ (F.𝔓.e b) y v) :=
    DFunLike.congr_fun ((F.𝔮 b).hR.ev_resF (F.𝔓.hC b) F.hB 0 _ y) v
  have h3 : evF 0 (F.𝔓.e b y) (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) (tm _ _ (F.𝔓.e b) y v) = embC F.X.L.emb J.Jtilde (F.X.B.u (F.𝔓.e b y)) w :=
    h2.symm.trans ((congrArg (fun ζ => evF 0 y ζ v) hk.symm).trans (e1.trans (congrArg (fun q => embC F.X.L.emb J.Jtilde q w) ((F.𝔓.hR b).u y))))
  refine h1.trans ((congrArg (fun z => (crdL F.X.N z).1) h3).trans ?_)
  rw [crdL_embC hφ 𝒜]
  exact 𝒜.aP_tv _ _

end FaceSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["evF_centre", "exists_value_act", "IsUnitAt", "exists_isUnitAt", "act", "value", "value_part"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
