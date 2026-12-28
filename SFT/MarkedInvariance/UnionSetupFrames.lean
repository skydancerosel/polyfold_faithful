import SFT.MarkedInvariance.UnionSetupRestr
import SFT.MarkedInvariance.UnionFrameSign
import SFT.MarkedInvariance.UnionCentresAll
import SFT.Invariance.UnionAtSetup

/-!
# The sign of a union with a common part in frames of the kernels, for all dimensions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), 1.8, 1.9 and 2.3.

Let `α = W₁ ∪ W₂` be a building with one floor, such that the common part `W₁ ∩ W₂` has no punctures. The kernels at `α`, `W₁`, `W₂`, `W₁ ∩ W₂` can have any dimensions.

* `decoFrameSign`: the sign of a frame of the kernel of an operator, for the orientation which belongs to a decoration.
* `IsFrameUnionSetup`: the sign rule for frames `(a, b, c)`, `(a₀, c₀)`, `(a₁, b₁)`, `a₂` which are restrictions of each other (`UnionFrames`), for every system of compatible charts at a smooth object: `sign(a, b, c) = faceSign(∅) sign(a₀, c₀) sign(a₁, b₁) sign(a₂)`.
* **`isFrameUnionSetup_limDeco`**: the rule holds for the orientations `limDeco`, at buildings without nodes and without trivial cylinders. A marked sphere is not needed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. A variation which does not move the building does not move its parts -/

namespace UnionSetup

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection R.S.A.P R.F)
  {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet}
  (S : CentreSetup R 𝔉 bp hys) (hT : S.T = F.T) (Sb : ∀ k, CentreSetup R 𝔉 bp (hyb k)) (hTb : ∀ k, (Sb k).T = F.Tb k)

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
include S hT Sb hTb in
/-- **A variation whose derivative at the building is `0` has the derivative `0` at each part.** -/
theorem dgb_eq_zero (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hcy : ∀ z, ¬ F.B.IsTrivialCyl z) (k : Fin 3)
    (ray : ∀ y ∈ (F.Xb k).B.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (F.e k y) = r • tm (F.Xb k).Srf F.X.Srf (F.e k) y (((Sb k).withT (hTb k)).d.ray y))
    (hord : Surjective (F.e k) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S))
    {T : ↥((partGerm G hd hs).point hys).T →L[ℝ] ↥((partGerm G hd hs).point hys).K} (hS : T ∈ ((partGerm G hd hs).point hys).linSet R.F) {T' : ↥((partGerm G hd hs).pointb hyb k).T →L[ℝ] ↥((partGerm G hd hs).pointb hyb k).K} (hS' : T' ∈ ((partGerm G hd hs).pointb hyb k).linSet R.F)
    (hres : ∀ w, (partGerm G hd hs).res hys hyb k (T ((partGerm G hd hs).dg hys w)) = T' ((partGerm G hd hs).dgb hyb k w)) {w : (partGerm G hd hs).V 0} (hw : (partGerm G hd hs).dg hys w = 0) : (partGerm G hd hs).dgb hyb k w = 0 := by
  refine Exists.elim ((F.agree k).exists_partIso (J := J) (h0 := F.top) (hB := F.X.hB) (hC := (F.Xb k).hB)) fun τ hτ => ?_
  have hc : ∀ z, ¬ (F.Xb k).B.IsTrivialCyl z := fun z h1 => hcy _ (((F.agree k).isTrivialCyl_iff F.X.hB.floor_node z).1 h1)
  have H := CentreSetup.restr_onto (S.withT hT) ((Sb k).withT (hTb k)) (e₀ := F.e k) (h := F.agree k) (h0 := F.top) (τ := τ) hcy hc hd hF hsec hS hS' hτ.1 hτ.2 (Rel₀ := fun t t' => ∃ w, (partGerm G hd hs).dg hys w = t ∧ (partGerm G hd hs).dgb hyb k w = t')
    (fun t => Exists.elim (dg_surjective G hd hs t) fun w hw => ⟨_, w, hw, rfl⟩) (isRestrPair_of G hd hs S hT Sb hTb k hτ.1 hτ.2 hres) ray hord
  exact H.2 _ ⟨w, hw, rfl⟩

end UnionSetup

/-! ## 2. The rule -/

section Sign

open Building

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

/-- **The sign of a frame `a` of the kernel of `L`**, for the orientation which `o` gives to the decoration `d`. At an object which is not smooth it is `0`. -/
def decoFrameSign {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (o : DecoOrientation hF bp) (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (L : Op R x) {k : ℕ} (a : Fin k → R.S.A.X.PObj.tangentFiber x) : ℚ :=
  open Classical in if hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet then frameSign (linOr hF.2 hys (o x T d hys) L) fun i => (a i).1 else 0

theorem decoFrameSign_eq {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {o : DecoOrientation hF bp} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} {L : Op R x} {k : ℕ} {a : Fin k → R.S.A.X.PObj.tangentFiber x}
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) : decoFrameSign o x T d L a = frameSign (linOr hF.2 hys (o x T d hys) L) fun i => (a i).1 := dif_pos hys

set_option maxHeartbeats 2000000 in
-- the types of the operators in the charts are large
/-- **The sign rule of a union with a common part, in frames**, for every system of compatible charts at a smooth object whose centre is `α` and whose parts are `W₁`, `W₂` and `W₁ ∩ W₂`. The isomorphisms of the parts and the decoration of the union are chosen after the charts and before the operators and the frames. -/
def IsFrameUnionSetup (par : orbits H → ZMod 2) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (Cls : Building H 3 (δ.δ 0).δ → Prop) (o : DecoOrientation hF bp) : Prop :=
  ∀ {α : Building H 3 (δ.δ 0).δ}, α.data.top = 0 → Cls α → (∀ z, ¬ α.data.IsTrivialCyl z) → ∀ {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0), W₁ ∪ W₂ = univ → (Building.part hc).data.neg = ∅ → (Building.part hc).data.pos = ∅ →
    ∀ (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)),
      ∀ {x : R.S.A.X.PObj.Level 1}, R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → ∀ (F : UnionSetup R x (Fin 3)) (g : Building.Iso (bld F.hB) α), (∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k) → ∀ {U : Set (F.X.Var 0)} (G : F.GermDom U),
      ∃ (f₁ : Building.Iso (Building.part h₁) ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (F.xb 0)))) (f₂ : Building.Iso (Building.part h₂) ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (F.xb 1)))) (fc : Building.Iso (Building.part hc) ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (F.xb 2)))) (e : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.N.map (Building.part h₂).data.orbit ++ d₁.N.map (Building.part h₁).data.orbit ∧ e.P.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.P.map (Building.part h₂).data.orbit ++ d₁.P.map (Building.part h₁).data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ b, Op R (F.xb b)), (F.germ G).Related L Lb →
              (∃ S ∈ ((F.germ G).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).point hys) L S) → (∀ b, ∃ S ∈ ((F.germ G).pointb hyb b).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).pointb hyb b) (Lb b) S) → Surjective L → (∀ b, Surjective (Lb b)) →
                ∀ {m q p : ℕ} {a : Fin m → R.S.A.X.PObj.tangentFiber x} {b : Fin q → R.S.A.X.PObj.tangentFiber x} {c : Fin p → R.S.A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (F.xb k)} {b₁ : Fin q → R.S.A.X.PObj.tangentFiber (F.xb 1)} {c₀ : Fin p → R.S.A.X.PObj.tangentFiber (F.xb 0)},
                  UnionFrames (F.germ G) L Lb a b c a' b₁ c₀ →
                decoFrameSign o x F.T e L (Fin.append (Fin.append a b) c) = faceSign (emptyMatching _ _) d₁ d₂ par * decoFrameSign o (F.xb 0) (F.Tb 0) (d₁.map f₁) (Lb 0) (Fin.append (a' 0) c₀) * decoFrameSign o (F.xb 1) (F.Tb 1) (d₂.map f₂) (Lb 1) (Fin.append (a' 1) b₁) * decoFrameSign o (F.xb 2) (F.Tb 2) (dc.map fc) (Lb 2) (a' 2)

/-- The parity of the dimension of the kernel at a part is the sum of the parities at its ends, up to one. -/
theorem wpar_eq_of_finrank {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {β : Building H 3 (δ.δ 0).δ} {y : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 y)) (i : Nonempty (Building.Iso β (T.bld (R.S.A.X.PObj.levelVal 1 y))))
    (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y)} {L : Op R y} (hL : ∃ S ∈ p.linSet R.F, Polyfold.SBLocalization.Reads p L S) (h1 : Surjective L) {m : ℕ} (h2 : m = Module.finrank ℝ (LinearMap.ker L)) (d : Deco bp β) :
    Weyl.wpar (Building.ptPar (czParity J) β) (d.P ++ d.N) = (m : ZMod 2) + 1 := by
  have h := hasInd_parity hn hR hF (hasInd_of_reads (hF := hF) ((class_bld T).trans (buildingClass_eq.2 i).symm) hs hL h1 h2.symm) d
  rw [h]
  push_cast
  ring

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- **The sign rule of a union with a common part, in frames of the kernels**, for the orientations `limDeco`, buildings with one floor without nodes, and every system of compatible charts at a smooth object. The common part has no punctures. The kernels can have any dimensions. -/
theorem isFrameUnionSetup_limDeco (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) :
    IsFrameUnionSetup (czParity J) (fun β => β.IsSmoothFloor) (limDeco hd hX hF hft hsec hn hb) := by
  intro α _ hCls hcyl W₁ W₂ h₁ h₂ hc hcov hN hP d₁ d₂ dc x hx F g hg U G
  have hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => match b with
    | 0 => F.smooth_xb g 0 h₁ (hg 0)
    | 1 => F.smooth_xb g 1 h₂ (hg 1)
    | 2 => F.smooth_xb g 2 hc (hg 2)
  have C := F.isCommonGerm h₁ h₂ hc hcov g hg G
  refine Exists.elim (exists_unionCentres_all hd hX hF hft hsec hn hb hCls hcyl h₁ h₂ hc hcov hN hP d₁ d₂ dc F g hg hx hyb) fun g' K => ?_
  refine Exists.elim K fun f₁ K => Exists.elim K fun f₂ K => Exists.elim K fun fc K => Exists.elim K fun e K => Exists.elim K fun he K => Exists.elim K fun S K => Exists.elim K fun Sb K => Exists.elim K fun hT K => Exists.elim K fun hTb K => ?_
  refine ⟨f₁, f₂, fc, e, he.map_orbit.1, he.map_orbit.2, fun hys hyb' L Lb hrel hL hLb hsL hsur m q' p a b c a' b₁ c₀ hfr => ?_⟩
  have o := K.1
  have o₀ := K.2.1
  have o₁ := K.2.2.1
  have o₂ := K.2.2.2.1
  have ray := K.2.2.2.2.1
  have hl₂ : ((Sb 2).withT (hTb 2)).l = [] := List.eq_nil_iff_forall_not_mem.2 fun y _ => by
    have h1 : ∀ S' : CentreSetup R 𝔉 bp (hyb 2), S' = Sb 2 → S'.l = [] := fun S' h => h ▸ K.2.2.2.2.2.1
    exact List.not_mem_nil (h1 _ ((Sb 2).withT_eq (hTb 2)) ▸ ((Sb 2).withT (hTb 2)).all y)
  refine Exists.elim K.2.2.2.2.2.2 fun P₁ K => Exists.elim K fun N₁ K => Exists.elim K fun P₂ K => Exists.elim K fun N₂ K => ?_
  have q := K.1
  have q₀ := K.2.1
  have q₁ := K.2.2.1
  have hsg := K.2.2.2
  -- the parities of the dimensions
  have w₁ := wpar_eq_of_finrank (hF := hF) hn hd (F.Tb 0) C.2.2.iso₁ (hyb 0) (hLb 0) (hsur 0) hfr.card₀ d₁
  have w₂ := wpar_eq_of_finrank (hF := hF) hn hd (F.Tb 1) C.2.2.iso₂ (hyb 1) (hLb 1) (hsur 1) hfr.card₁ d₂
  have wc := wpar_eq_of_finrank (hF := hF) hn hd (F.Tb 2) C.2.2.isoc (hyb 2) (hLb 2) (hsur 2) hfr.card₂ dc
  have e1 : dc.P = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => (hP ▸ (dc.memP y).1 hy : y ∈ (∅ : Set _))
  have e2 : dc.N = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => (hN ▸ (dc.memN y).1 hy : y ∈ (∅ : Set _))
  rw [e1, e2] at wc
  have wc' : (0 : ZMod 2) = (m : ZMod 2) + 1 := wc
  have hpq : ((p * q' : ℕ) : ZMod 2) = Weyl.wpar (Building.ptPar (czParity J) (Building.part h₁)) (d₁.P ++ d₁.N) * Weyl.wpar (Building.ptPar (czParity J) (Building.part h₂)) (d₂.P ++ d₂.N) := by
    rw [w₁, w₂]
    push_cast
    linear_combination (-(p : ZMod 2) - (q' : ZMod 2) - ((m : ZMod 2) + 1)) * wc'.symm
  -- the orders
  have hp : (P₂ ++ P₁ ++ (N₂ ++ N₁)).Perm (P₁ ++ N₁ ++ (P₂ ++ N₂)) := List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  have hmem : ∀ y ∈ P₁ ++ N₁ ++ (P₂ ++ N₂), y ∈ (endSystem δ F.X.hB).Γ := fun y hy => by
    have h1 : y ∈ (S.withT hT).l.map (fun y => (y.1 : F.X.Srf.S)) := q.symm ▸ hp.mem_iff.2 hy
    exact Exists.elim (List.mem_map.1 h1) fun z hz => hz.2 ▸ z.2
  refine Exists.elim ((Set.range_list_map_coe _).superset hmem : P₁ ++ N₁ ++ (P₂ ++ N₂) ∈ range (List.map ((↑) : (endSystem δ F.X.hB).Γ → F.X.Srf.S))) fun l₁ hl₁ => ?_
  have hl₁' := hl₁.trans (congrArg₂ (· ++ ·) q₀ q₁).symm
  have hord : ∀ k k' : Fin 3, ((Sb k').withT (hTb k')).l = [] → (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S) := fun k k' h1 hk => by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 := List.append_eq_nil_iff.1 (q₁.symm.trans (congrArg (List.map fun y => F.e 1 y.1) h1))
      exact q₀.trans (Eq.trans (by rw [h2.1, h2.2]; rfl) q.symm)
    · have h2 := List.append_eq_nil_iff.1 (q₀.symm.trans (congrArg (List.map fun y => F.e 0 y.1) h1))
      exact q₁.trans (Eq.trans (by rw [h2.1, h2.2, List.append_nil, List.append_nil]) q.symm)
  have hno : ∀ y, y ∉ (F.Xb 2).B.punct := fun y hy => List.not_mem_nil (hl₂ ▸ ((Sb 2).withT (hTb 2)).all ⟨y, hy⟩)
  have hall : ∀ k, Surjective (F.e k) → ((Sb k).withT (hTb k)).l.map (fun y => F.e k y.1) = (S.withT hT).l.map fun y => (y.1 : F.X.Srf.S) := fun k h1 => by
    have hem : ∀ k', range (F.e k') ⊆ range (F.e 2) → ((Sb k').withT (hTb k')).l = [] := fun k' h2 => List.eq_nil_iff_forall_not_mem.2 fun y _ => Exists.elim (h2 (mem_range_self y.1)) fun z hz => hno z (((F.agree 2).punct z).1 (hz ▸ ((F.agree k').punct y.1).2 y.2))
    match k, h1 with
    | 0, h1 => exact hord 0 1 (hem 1 fun z hz => C.2.1 ▸ ⟨h1 z, hz⟩) (Or.inl ⟨rfl, rfl⟩)
    | 1, h1 => exact hord 1 0 (hem 0 fun z hz => C.2.1 ▸ ⟨hz, h1 z⟩) (Or.inr ⟨rfl, rfl⟩)
    | 2, h1 =>
      have h2 : (S.withT hT).l = [] := List.eq_nil_iff_forall_not_mem.2 fun y _ => Exists.elim (h1 y.1) fun z hz => hno z (((F.agree 2).punct z).1 (hz ▸ y.2))
      rw [h2, hl₂]; rfl
  have hsgn : (-1 : ℚ) ^ ((Weyl.koszulExp (ptPr (S.withT hT).𝒪 𝔉) (S.withT hT).l l₁).val + 0 + p * q') = faceSign (emptyMatching (Building.part h₁) (Building.part h₂)) d₁ d₂ (czParity J) := by
    have k1 := ChartData.koszulExp_eq (𝔉 := 𝔉) F.level (S.withT hT).𝒪 (S.withT hT).nodup q hl₁ hp
    rw [add_zero, pow_add, Weyl.neg_one_pow_val, ← Weyl.χ_natCast (p * q'), hpq, ← Weyl.χ_add]
    exact (congrArg (fun k => Weyl.χ (k + _)) k1).trans hsg.symm
  -- the operators
  refine Exists.elim hL fun T hT' => ?_
  refine Exists.elim (Classical.axiom_of_choice hLb) fun T' hT'b => ?_
  have hres : ∀ k w, (UnionSetup.partGerm G hd hF.2.isScSmooth.1).res hx hyb k (T ((UnionSetup.partGerm G hd hF.2.isScSmooth.1).dg hx w)) = T' k ((UnionSetup.partGerm G hd hF.2.isScSmooth.1).dgb hyb k w) := fun k w =>
    congrFun ((UnionSetup.partGerm G hd hF.2.isScSmooth.1).related_chart hx hyb hrel (fun _ _ _ y => y.elim) hT'.2 (fun b => (hT'b b).2) w).1 k
  have FB := UnionSetup.fourBlocksRestr_or G hd hF.2.isScSmooth.1 S hT Sb hTb hF hsec (fun z h1 => hcyl _ ((isTrivialCyl_iso g z).2 h1)) C.1 C.2.1 ray hl₂ hord hl₁' hT'.1 (fun b => (hT'b b).1) hres o o₀ o₁ o₂
  have h0 : ∀ w, (UnionSetup.partGerm G hd hF.2.isScSmooth.1).dg hx w = 0 → ∀ b, (UnionSetup.partGerm G hd hF.2.isScSmooth.1).dgb hyb b w = 0 := fun w hw k =>
    UnionSetup.dgb_eq_zero G hd hF.2.isScSmooth.1 S hT Sb hTb hF hsec (fun z h1 => hcyl _ ((isTrivialCyl_iso g z).2 h1)) k (ray k) (hall k) hT'.1 (hT'b k).1 (hres k) hw
  rw [decoFrameSign_eq hx, decoFrameSign_eq (hyb 0), decoFrameSign_eq (hyb 1), decoFrameSign_eq (hyb 2)]
  refine FB _ fun Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T₁ T₀ A₁ r₁ A₂ r₂ A Γ a₁ g₁ s B Γ₂ a₀ g₀ s' Θ Λ k I I' es es' hA hA₂ hq hcom hΘ => ?_
  have Z := frameSign_four hF.2 (𝔤 := UnionSetup.partGerm G hd hF.2.isScSmooth.1) hx hyb h0 (limDeco hd hX hF hft hsec hn hb x F.T e hx) (fun b => match b with | 0 => limDeco hd hX hF hft hsec hn hb (F.xb 0) (F.Tb 0) (d₁.map f₁) (hyb 0) | 1 => limDeco hd hX hF hft hsec hn hb (F.xb 1) (F.Tb 1) (d₂.map f₂) (hyb 1) | 2 => limDeco hd hX hF hft hsec hn hb (F.xb 2) (F.Tb 2) (dc.map fc) (hyb 2))
    hrel hT'.1 hT'.2 (fun b => (hT'b b).1) (fun b => (hT'b b).2) hsL hsur hfr I I' (fun w => hA _ _ ⟨w, rfl, rfl⟩) (fun w => hA₂ _ _ ⟨w, rfl, rfl⟩) k hq hcom (fun w h h' => hΘ _ _ ⟨w, rfl, h⟩ ⟨w, rfl, rfl⟩ ⟨w, rfl, h'⟩)
  have hs : (-1 : ℚ) ^ (s + s' + p * q') = faceSign (emptyMatching (Building.part h₁) (Building.part h₂)) d₁ d₂ (czParity J) := (congrArg₂ (fun a b => (-1 : ℚ) ^ (a + b + p * q')) es es').trans hsgn
  exact Z.trans (congrArg (fun c => c * _ * _ * _) hs)

end Sign

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["dgb_eq_zero", "wpar_eq_of_finrank", "isFrameUnionSetup_limDeco"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
