import SFT.Orientation.UnionCentres

/-!
# The choices at the four centres of a union, for all parities

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Section 1.8.

`α = W₁ ∪ W₂` is a building in two parts whose common part has no punctures. The ends of `W_i` are `P_i`, `N_i`.

* `Weyl.koszulExp_union_all`: the change from `P₂ P₁ N₂ N₁` to `P₁ N₁ P₂ N₂` is `(-1)^{|N₂||P₁|}`, up to the sign `(-1)^{(|P₁| + |N₁|)(|P₂| + |N₂|)}`.
* `Building.faceSign_empty_eq_koszul_all`: the same for the ends as points of `α` and the sign `faceSign` of the empty matching.
* **`exists_unionCentres_all`**: compatible choices at `α`, `W₁`, `W₂` and `W₁ ∩ W₂`, with the orders of the punctures and with this sign. In `exists_unionCentres` the sum of the parities at the ends of `W₂` is even.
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

/-! ## 1. The words -/

namespace Weyl

variable {L : Type*} [DecidableEq L] (π : L → ZMod 2) {P₁ N₁ P₂ N₂ : List L}

/-- **The order of the ends of a union**, for all parities. -/
theorem koszulExp_union_all (hn : (P₂ ++ N₂ ++ P₁ ++ N₁).Nodup) :
    koszulExp π (P₂ ++ N₂ ++ P₁ ++ N₁) (P₂ ++ P₁ ++ N₂ ++ N₁) = koszulExp π (P₂ ++ P₁ ++ (N₂ ++ N₁)) ((P₁ ++ N₁) ++ (P₂ ++ N₂)) + wpar π (P₁ ++ N₁) * wpar π (P₂ ++ N₂) := by
  have p1 : (P₂ ++ N₂ ++ P₁ ++ N₁).Perm (P₂ ++ P₁ ++ N₂ ++ N₁) := List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  have p2 : (P₂ ++ N₂ ++ P₁ ++ N₁).Perm ((P₁ ++ N₁) ++ (P₂ ++ N₂)) := List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  have hn' : ((P₂ ++ N₂) ++ (P₁ ++ N₁)).Nodup := by simpa only [List.append_assoc] using hn
  have h1 := koszulExp_trans π p1.symm p2 (p1.nodup_iff.1 hn)
  have h2 : koszulExp π (P₂ ++ N₂ ++ P₁ ++ N₁) ((P₁ ++ N₁) ++ (P₂ ++ N₂)) = wpar π (P₂ ++ N₂) * wpar π (P₁ ++ N₁) := by
    rw [show P₂ ++ N₂ ++ P₁ ++ N₁ = (P₂ ++ N₂) ++ (P₁ ++ N₁) by simp, koszulExp_swap π hn']
  rw [h2, koszulExp_comm π p1.symm (p1.nodup_iff.1 hn)] at h1
  rw [← List.append_assoc (P₂ ++ P₁) N₂ N₁, h1, mul_comm (wpar π (P₁ ++ N₁)), add_assoc, two_eq_zero', add_zero]

end Weyl

/-! ## 2. The sign of the empty matching -/

/-- **The sign of the empty matching at a union**, for the change from `P₂ P₁ N₂ N₁` to `P₁ N₁ P₂ N₂` and all parities. -/
theorem Building.faceSign_empty_eq_koszul_all {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (par : orbits H → ZMod 2) [DecidableEq α.dom.S] (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (d₁ : Deco bp (part h₁)) (d₂ : Deco bp (part h₂))
    (hn : (d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁)).Nodup) :
    faceSign (emptyMatching (part h₁) (part h₂)) d₁ d₂ par = Weyl.χ (Weyl.koszulExp (ptPar par α) (d₂.P.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ (d₂.N.map (partIncl h₂) ++ d₁.N.map (partIncl h₁)))
      ((d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁)) ++ (d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂))) + Weyl.wpar (ptPar par (part h₁)) (d₁.P ++ d₁.N) * Weyl.wpar (ptPar par (part h₂)) (d₂.P ++ d₂.N)) := by
  rw [faceSign_empty_eq_koszul par h₁ h₂ d₁ d₂ hn, Weyl.koszulExp_union_all _ hn, ← List.map_append, ← List.map_append, wpar_map_partIncl, wpar_map_partIncl]

/-! ## 3. The four centres -/

set_option maxHeartbeats 3200000 in
-- the types of the choices are large
/-- **The choices at the four centres of `α = W₁ ∪ W₂`**: at `α`, `W₁`, `W₂` and `W₁ ∩ W₂`, in compatible charts. Their orientations are `limDeco` for the decoration of the union and for `d₁`, `d₂`, `d_c`; the markers agree up to positive factors; the order at `α` is `P₂ P₁ N₂ N₁` and the orders at the parts are `P₁ N₁`, `P₂ N₂` and the empty one; and the sign of the change from `P₂ P₁ N₂ N₁` to `P₁ N₁ P₂ N₂` is the sign of the empty matching, times `(-1)^{w₁ w₂}` for the sums `w₁`, `w₂` of the parities at the ends of `W₁` and `W₂`. -/
theorem exists_unionCentres_all (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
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
        -- the sign
        ∀ [DecidableEq F.X.Srf.S], faceSign (emptyMatching (part h₁) (part h₂)) d₁ d₂ (czParity J) =
          Weyl.χ (Weyl.koszulExp (Building.ptPar (czParity J) (bld F.hB)) (P₂ ++ P₁ ++ (N₂ ++ N₁)) (P₁ ++ N₁ ++ (P₂ ++ N₂)) + Weyl.wpar (Building.ptPar (czParity J) (part h₁)) (d₁.P ++ d₁.N) * Weyl.wpar (Building.ptPar (czParity J) (part h₂)) (d₂.P ++ d₂.N)) := by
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
  · intro _
    classical
    have hnd := nodup_union hα.1 hcyl h₁ h₂ hc hN hP d₁ d₂
    rw [Building.faceSign_empty_eq_koszul_all (czParity J) h₁ h₂ d₁ d₂ hnd]
    exact congrArg (fun k => Weyl.χ (k + _)) (Building.koszulExp_iso g.symm (czParity J) hnd).symm

end SFT
