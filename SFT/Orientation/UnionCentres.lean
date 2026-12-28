import SFT.Orientation.BreakDeco
import SFT.Orientation.GermPieces
import SFT.Invariance.UnionSetup
import SFT.Invariance.UnionLabels
import SFT.Invariance.UnionOrder

/-!
# The choices at the centres of a union and of its parts

Let `α` have one floor, no nodes and no trivial cylinders, let `α = W₁ ∪ W₂`, and let `c = W₁ ∩ W₂` have no free punctures. Let `F` be a system of compatible charts at `α` and at the parts `W₁`, `W₂`, `c`. For decorations `d₁`, `d₂`, `d_c` of the parts there are choices
for the orientations at the four centres in the charts of `F` (`CentreSetup`), such that

* the orientations are `limDeco` for the decoration of the union (`IsUnionDeco`) and for `d₁`, `d₂`, `d_c`,
* the markers at the ends of the parts are carried by the inclusions to those of the union, up to positive factors,
* the order of the ends at `α` is `P₂ P₁ N₂ N₁`; at the parts it is `P₁ N₁`, `P₂ N₂`, and it is empty at `c`,
* the change from `P₂ P₁ N₂ N₁` to `P₁ N₁ P₂ N₂` has the sign `faceSign` of the empty matching, if the sum of the parities at the ends of `W₂` is even.

The result is `exists_unionCentres`. It belongs to the orientations of the moduli spaces for buildings which are not connected (Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.8).

* `Building.IsSmoothFloor.exists_centreSetup_read`: the choices at one centre, with the orders and the markers read by an isomorphism with the centre of the chart.
* `UnionSetup.exists_partIso`: a part of `α` is the building at the centre of the chart of the part, over the inclusions.
* `UnionSetup.marker_part`: the markers at the ends of a part. `Building.koszulExp_iso`: the sign of a change of the order along an isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle SFT.Orientation BuildingDisks EndSystem

attribute [local instance] ChartData.decEnds ChartData.finEnds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

/-! ## 1. The choices at one centre, with their orders and markers -/

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- **The choices at the centre of a given chart, read by an isomorphism `k`** of `v` with the building at the centre of the chart of `T`: there are an isomorphism `f_v` of `v` with the building over `x` and choices `S` in the chart of `T`, whose orientation is `limDeco` for `f_v d`, whose order is that of `d`, and whose markers are positive multiples of those of `d`. -/
theorem Building.IsSmoothFloor.exists_centreSetup_read (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {v : Building H 3 (δ.δ 0).δ} (nv : v.IsSmoothFloor) (d : Deco bp v) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hc : (T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T.i.X.center) (k : Iso v (bld T.i.X.hB)) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    ∃ (fv : Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))) (S : CentreSetup R 𝔉 bp hys) (hT : S.T = T), S.or hd hF hsec = limDeco hd hX hF hft hsec hn hb x T (d.map fv) hys ∧
      (∀ y ∈ v.data.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (k.φ.φ y) = r • k.φ.D y (d.ray y)) ∧ (S.withT hT).l.map (fun y => (y.1 : T.i.X.Srf.S)) = d.P.map k.φ.φ ++ d.N.map k.φ.φ ∧ (d.P = [] → d.N = [] → S.l = []) := by
  obtain ⟨G, hG, -⟩ := exists_iso_transport_pr (bp := bp) T.i.X (T.pt (R.S.A.X.PObj.levelVal 1 x)).2 hc
  obtain ⟨-, S, hT, hS, hor⟩ := nv.exists_centreSetup (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) d T hc (k.trans G) hys
  refine ⟨k.trans G, S, hT, hor, ?_⟩
  subst hT
  have h1 := (S.isCentreIso_self hG).rel (k.trans G) hS
  have e : (k.trans G).trans G.symm = k := Building.Iso.ext (NodedSurface.Iso.ext fun z => G.φ.φ.symm_apply_apply _)
  rw [e] at h1
  have ho : S.l.map (fun y => (y.1 : S.T.i.X.Srf.S)) = d.P.map k.φ.φ ++ d.N.map k.φ.φ := (show _ = S.d.P ++ S.d.N from S.order).trans (congrArg₂ (· ++ ·) h1.2.1 h1.1)
  refine ⟨fun y hy => h1.2.2.2 y (isFree_of_mem_punct nv.1 hy), ho, fun a b => ?_⟩
  rw [a, b] at ho
  exact List.map_eq_nil_iff.1 ho

/-! ## 2. The parts of the building at the centre -/

/-- Let `k : v ≅ C` lie over `g : B ≅ α` and the inclusions `e`, `ι` of the parts. Then the tangent maps agree. -/
theorem tm_isEmb_of_over {X Y V A : NodedSurface} {e : Y.S → X.S} (he : NodedSurface.IsEmb (X := X) (Y := Y) e) {ι : V.S → A.S} (hι : ∀ y t, tm V A ι y t = t) (g : X.Iso A) (k : V.Iso Y) (h : ∀ y, g.φ (e (k.φ y)) = ι y) (y : V.S) (t : E2) :
    tm Y X e (k.φ y) (k.D y t) = g.symm.D (ι y) t := by
  have h1 : tm V A ι y t = g.D (e (k.φ y)) (tm Y X e (k.φ y) (k.D y t)) := by
    rw [show ι = fun y => g.φ (e (k.φ y)) from funext fun y => (h y).symm]
    refine (NodedSurface.IsEmb.tm_comp (NodedSurface.isEmb_iso g) (he.comp (NodedSurface.isEmb_iso k)) y t).trans (congrArg _ ?_)
    exact NodedSurface.IsEmb.tm_comp he (NodedSurface.isEmb_iso k) y t
  rw [hι] at h1
  rw [← h y]
  conv_rhs => rw [h1]
  exact (g.D_symm_apply _ _).symm

/-- **The part of `α` is the building at the centre of the chart of the part**, by an isomorphism over `g`. -/
theorem UnionSetup.exists_partIso {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} (F : UnionSetup R x 𝒦) {α : Building H 3 (δ.δ 0).δ} (g : Iso (bld F.hB) α) (b : 𝒦) {W : Set α.dom.S} (hW : α.data.IsPart W 0 0) (hg : g.φ.φ '' range (F.e b) = W) :
    ∃ k : Iso (part hW) (bld (F.hC b)), ∀ y, g.φ.φ (F.e b (k.φ.φ y)) = Building.partIncl hW y := by
  have h1 : BuildingData.Agree (F.e b) (bld (F.hC b)).data (bld F.hB).data 0 := by
    have h2 := (F.𝔮 b).agree
    have h3 := (F.𝔮 b).i.2
    have h4 := F.top
    rwa [show ((F.𝔮 b).i : ℕ) = 0 by omega] at h2
  have hr : (fun y => g.symm.φ.φ (Building.partIncl hW y)) '' univ = range (F.e b) := by
    rw [image_univ, range_comp' g.symm.φ.φ, show range (Building.partIncl hW) = W from α.dom.range_incl hW.clopen, ← hg]
    exact g.φ.φ.symm_image_image _
  exact ⟨isoOfAgree (agree_part hW) h1 g.symm hr, fun y => (congrArg g.φ.φ (isoOfAgree_apply (agree_part hW) h1 g.symm hr y)).trans (g.φ.φ.apply_symm_apply _)⟩

/-- The ends of a part, as points of the union. -/
theorem map_ends_part {A B C D : Type*} {k : A → B} {e : B → D} {i : A → C} {s : C → D} (h : ∀ y, e (k y) = s (i y)) (P N : List A) : (P.map k ++ N.map k).map e = (P.map i).map s ++ (N.map i).map s := by
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map, show e ∘ k = s ∘ i from funext h]

/-- The sign of the change of the order of the ends is the same in isomorphic buildings. -/
theorem Building.koszulExp_iso {α β : Building H 3 (δ.δ 0).δ} [DecidableEq α.dom.S] [DecidableEq β.dom.S] (f : Iso α β) (par : orbits H → ZMod 2) {P₁ N₁ P₂ N₂ : List α.dom.S} (hn : (P₂ ++ N₂ ++ P₁ ++ N₁).Nodup) :
    Weyl.koszulExp (Building.ptPar par β) (P₂.map f.φ.φ ++ P₁.map f.φ.φ ++ (N₂.map f.φ.φ ++ N₁.map f.φ.φ)) (P₁.map f.φ.φ ++ N₁.map f.φ.φ ++ (P₂.map f.φ.φ ++ N₂.map f.φ.φ)) = Weyl.koszulExp (Building.ptPar par α) (P₂ ++ P₁ ++ (N₂ ++ N₁)) (P₁ ++ N₁ ++ (P₂ ++ N₂)) := by
  simp only [← List.map_append]
  have p1 : (P₂ ++ P₁ ++ (N₂ ++ N₁)).Perm (P₂ ++ N₂ ++ P₁ ++ N₁) := List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  have p2 : (P₂ ++ P₁ ++ (N₂ ++ N₁)).Perm (P₁ ++ N₁ ++ (P₂ ++ N₂)) := List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  refine (Weyl.koszulExp_map (Building.ptPar par β) (fun y => f.φ.φ y) p2 ((p1.nodup_iff.2 hn).map f.φ.φ.injective)).trans ?_
  exact congrArg (fun π => Weyl.koszulExp π (P₂ ++ P₁ ++ (N₂ ++ N₁)) (P₁ ++ N₁ ++ (P₂ ++ N₂))) (funext fun y => congrArg (opar par) (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt y))

/-- The markers at the ends of a part, if they are those of `d` at `W` and those of `e₀` at `α`. -/
theorem UnionSetup.marker_part {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} (F : UnionSetup R x 𝒦) {α : Building H 3 (δ.δ 0).δ} (hp : α.IsPlain) (g : Iso (bld F.hB) α) (b : 𝒦) {W : Set α.dom.S} (hW : α.data.IsPart W 0 0) {k : Iso (part hW) (bld (F.hC b))} (hk : ∀ y, g.φ.φ (F.e b (k.φ.φ y)) = Building.partIncl hW y)
    {e₀ : Deco bp α} {d : Deco bp (part hW)} (he : ∀ y, y ∈ (part hW).data.pos ∨ y ∈ (part hW).data.neg → e₀.ray (Building.partIncl hW y) = d.ray y) {ρ : F.X.Srf.S → E2} {ρ' : (F.Xb b).Srf.S → E2}
    (h : ∀ y ∈ α.data.punct, ∃ r : ℝ, 0 < r ∧ ρ (g.symm.φ.φ y) = r • g.symm.φ.D y (e₀.ray y)) (h' : ∀ y ∈ (part hW).data.punct, ∃ r : ℝ, 0 < r ∧ ρ' (k.φ.φ y) = r • k.φ.D y (d.ray y)) :
    ∀ y ∈ (F.Xb b).B.punct, ∃ r : ℝ, 0 < r ∧ ρ (F.e b y) = r • tm (F.Xb b).Srf F.X.Srf (F.e b) y (ρ' y) := fun y hy => by
  obtain ⟨w, rfl⟩ := k.φ.φ.surjective y
  have hw : w ∈ (part hW).data.pos ∨ w ∈ (part hW).data.neg := ((mem_punct_iff_of_top (X := F.Xb b) (F.𝔮 b).top).1 hy).imp (fun h => (k.φ.φ.injective.mem_set_image).1 (k.pos.symm ▸ h)) fun h => (k.φ.φ.injective.mem_set_image).1 (k.neg.symm ▸ h)
  have hw' : w ∈ (part hW).data.punct := hw.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)
  have hz : Building.partIncl hW w ∈ α.data.punct := hw.elim (fun h => Or.inl (Or.inl ((hp.pos_part hW w).2 h))) fun h => Or.inr (Or.inl ((hp.neg_part hW w).2 h))
  obtain ⟨r, hr, h1⟩ := h _ hz
  obtain ⟨r', hr', h2⟩ := h' w hw'
  have h3 : g.symm.φ.φ (Building.partIncl hW w) = F.e b (k.φ.φ w) := (congrArg _ (hk w).symm).trans (g.φ.φ.symm_apply_apply _)
  have h4 := tm_isEmb_of_over (F.𝔮 b).agree.emb (ι := Building.partIncl hW) (fun y t => tm_pval y t) g.φ k.φ hk w (d.ray w)
  refine ⟨r / r', div_pos hr hr', ?_⟩
  rw [h3, he w hw] at h1
  refine h1.trans (Eq.trans ?_ (congrArg (fun v => (r / r') • tm (F.Xb b).Srf F.X.Srf (F.e b) (k.φ.φ w) v) h2.symm))
  rw [map_smul, smul_smul, div_mul_cancel₀ _ hr'.ne']
  exact congrArg _ h4.symm

/-! ## 3. The four centres -/

set_option maxHeartbeats 3200000 in
-- the types of the choices are large
/-- **The choices at the four centres of `α = W₁ ∪ W₂`**: at `α`, `W₁`, `W₂` and `W₁ ∩ W₂`, in compatible charts. Their orientations are `limDeco` for the decoration of the union and for `d₁`, `d₂`, `d_c`; the markers agree up to positive factors; the order at `α` is `P₂ P₁ N₂ N₁` and the orders at the parts are `P₁ N₁`, `P₂ N₂` and the empty one; and the sign of the change from `P₂ P₁ N₂ N₁` to `P₁ N₁ P₂ N₂` is the sign of the empty matching, if the sum of the parities at the ends of `W₂` is even. -/
theorem exists_unionCentres (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {α : Building H 3 (δ.δ 0).δ} (hα : α.IsSmoothFloor) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hcov : W₁ ∪ W₂ = univ) (hN : (part hc).data.neg = ∅) (hP : (part hc).data.pos = ∅)
    (d₁ : Deco bp (part h₁)) (d₂ : Deco bp (part h₂)) (dc : Deco bp (part hc)) {x : R.S.A.X.PObj.Level 1} (F : UnionSetup R x (Fin 3)) (g : Iso (bld F.hB) α) (hg : ∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k)
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) :
    ∃ (g' : Iso α (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (f₁ : Iso (part h₁) ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (F.xb 0)))) (f₂ : Iso (part h₂) ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (F.xb 1)))) (fc : Iso (part hc) ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (F.xb 2))))
      (e : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (_ : IsUnionDeco h₁ h₂ g' d₁ d₂ e)
      (S : CentreSetup R 𝔉 bp hys) (Sb : ∀ b, CentreSetup R 𝔉 bp (hyb b)) (hT : S.T = F.T) (hTb : ∀ b, (Sb b).T = F.Tb b),
      S.or hd hF hsec = limDeco hd hX hF hft hsec hn hb x F.T e hys ∧ (Sb 0).or hd hF hsec = limDeco hd hX hF hft hsec hn hb (F.xb 0) (F.Tb 0) (d₁.map f₁) (hyb 0) ∧ (Sb 1).or hd hF hsec = limDeco hd hX hF hft hsec hn hb (F.xb 1) (F.Tb 1) (d₂.map f₂) (hyb 1) ∧ (Sb 2).or hd hF hsec = limDeco hd hX hF hft hsec hn hb (F.xb 2) (F.Tb 2) (dc.map fc) (hyb 2) ∧
      -- the markers
      (∀ b, ∀ y ∈ (F.Xb b).B.punct, ∃ r : ℝ, 0 < r ∧ (S.withT hT).d.ray (F.e b y) = r • tm (F.Xb b).Srf F.X.Srf (F.e b) y (((Sb b).withT (hTb b)).d.ray y)) ∧
      -- the orders
      (Sb 2).l = [] ∧
      ∃ P₁ N₁ P₂ N₂ : List F.X.Srf.S, (S.withT hT).l.map (fun y => (y.1 : F.X.Srf.S)) = P₂ ++ P₁ ++ (N₂ ++ N₁) ∧ ((Sb 0).withT (hTb 0)).l.map (fun y => F.e 0 y.1) = P₁ ++ N₁ ∧ ((Sb 1).withT (hTb 1)).l.map (fun y => F.e 1 y.1) = P₂ ++ N₂ ∧
        -- the sign; for `Weyl.wpar (Building.ptPar (czParity J) (part h₂)) (d₂.P ++ d₂.N) = 0` see `Building.wpar_eq_zero_of_common`
        ∀ [DecidableEq F.X.Srf.S], Weyl.wpar (Building.ptPar (czParity J) (part h₂)) (d₂.P ++ d₂.N) = 0 → faceSign (emptyMatching (part h₁) (part h₂)) d₁ d₂ (czParity J) = Weyl.χ (Weyl.koszulExp (Building.ptPar (czParity J) (bld F.hB)) (P₂ ++ P₁ ++ (N₂ ++ N₁)) (P₁ ++ N₁ ++ (P₂ ++ N₂))) := by
  obtain ⟨e₀, e1, e2, e3, e4⟩ := exists_isUnionDeco_refl hα.1 hcyl h₁ h₂ hc hcov hN hP d₁ d₂
  obtain ⟨k₁, o₁⟩ := F.exists_partIso g 0 h₁ (hg 0)
  obtain ⟨k₂, o₂⟩ := F.exists_partIso g 1 h₂ (hg 1)
  obtain ⟨kc, oc⟩ := F.exists_partIso g 2 hc (hg 2)
  have sm : ∀ {W : Set α.dom.S} (h : α.data.IsPart W 0 0), (part h).IsSmoothFloor := fun h => ⟨rfl, eq_empty_of_forall_notMem fun p hp => (hα.2 ▸ hp : p.map Subtype.val ∈ (∅ : Set _))⟩
  obtain ⟨g', S, hT, s1, s2, s3, -⟩ := hα.exists_centreSetup_read hd hX hF hft hsec hn hb e₀ F.T F.centred g.symm hys
  obtain ⟨f₁, S₁, hT₁, p1, p2, p3, -⟩ := (sm h₁).exists_centreSetup_read hd hX hF hft hsec hn hb d₁ (F.Tb 0) (F.centredb 0) k₁ (hyb 0)
  obtain ⟨f₂, S₂, hT₂, q1, q2, q3, -⟩ := (sm h₂).exists_centreSetup_read hd hX hF hft hsec hn hb d₂ (F.Tb 1) (F.centredb 1) k₂ (hyb 1)
  obtain ⟨fc, Sc, hTc, r1, r2, -, r4⟩ := (sm hc).exists_centreSetup_read hd hX hF hft hsec hn hb dc (F.Tb 2) (F.centredb 2) kc (hyb 2)
  have hp : α.IsPlain := ⟨hα.1, hcyl⟩
  have o : ∀ {b : Fin 3} {W : Set α.dom.S} {hW : α.data.IsPart W 0 0} {k : Iso (part hW) (bld (F.hC b))}, (∀ y, g.φ.φ (F.e b (k.φ.φ y)) = Building.partIncl hW y) → ∀ y, F.e b (k.φ.φ y) = g.symm.φ.φ (Building.partIncl hW y) := fun h y =>
    (g.φ.φ.symm_apply_apply _).symm.trans (congrArg _ (h y))
  refine ⟨g', f₁, f₂, fc, e₀.map g', ⟨congrArg (List.map g'.φ.φ) e1, congrArg (List.map g'.φ.φ) e2, fun y hy => (Deco.map_ray g' e₀ _).trans (congrArg _ (e3 y hy)), fun y hy => (Deco.map_ray g' e₀ _).trans (congrArg _ (e4 y hy))⟩,
    S, fun b => match b with | 0 => S₁ | 1 => S₂ | 2 => Sc, hT, fun b => match b with | 0 => hT₁ | 1 => hT₂ | 2 => hTc, s1, p1, q1, r1, fun b => ?_, r4 ?_ ?_,
    (d₁.P.map (Building.partIncl h₁)).map g.symm.φ.φ, (d₁.N.map (Building.partIncl h₁)).map g.symm.φ.φ, (d₂.P.map (Building.partIncl h₂)).map g.symm.φ.φ, (d₂.N.map (Building.partIncl h₂)).map g.symm.φ.φ, ?_, ?_, ?_, ?_⟩
  · match b with
    | 0 => exact UnionSetup.marker_part F hp g 0 h₁ o₁ e3 s2 p2
    | 1 => exact UnionSetup.marker_part F hp g 1 h₂ o₂ e4 s2 q2
    | 2 => exact UnionSetup.marker_part (d := dc) F hp g 2 hc oc (fun y hy => hy.elim (fun h => (hP ▸ h : y ∈ (∅ : Set _)).elim) fun h => (hN ▸ h : y ∈ (∅ : Set _)).elim) s2 r2
  · exact List.eq_nil_iff_forall_not_mem.2 fun y hy => (hP ▸ (dc.memP y).1 hy : y ∈ (∅ : Set _))
  · exact List.eq_nil_iff_forall_not_mem.2 fun y hy => (hN ▸ (dc.memN y).1 hy : y ∈ (∅ : Set _))
  · refine s3.trans ?_
    exact congrArg₂ (· ++ ·) ((congrArg (List.map g.symm.φ.φ) e2).trans List.map_append) ((congrArg (List.map g.symm.φ.φ) e1).trans List.map_append)
  · refine (List.map_map (l := (S₁.withT hT₁).l) (f := fun y => y.1) (g := F.e 0)).symm.trans ((congrArg (List.map (F.e 0)) p3).trans ?_)
    exact map_ends_part (o o₁) d₁.P d₁.N
  · refine (List.map_map (l := (S₂.withT hT₂).l) (f := fun y => y.1) (g := F.e 1)).symm.trans ((congrArg (List.map (F.e 1)) q3).trans ?_)
    exact map_ends_part (o o₂) d₂.P d₂.N
  · intro _ h0
    classical
    have hnd := nodup_union hα.1 hcyl h₁ h₂ hc hN hP d₁ d₂
    rw [faceSign_empty_eq_koszul' (czParity J) h₁ h₂ d₁ d₂ hnd h0]
    exact congrArg Weyl.χ (Building.koszulExp_iso g.symm (czParity J) hnd).symm

end SFT
