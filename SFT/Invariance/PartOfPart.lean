import SFT.Perturbation.ProductPositionPiece
import SFT.Perturbation.ProductPositionInsert
import SFT.Building.CutDeformation

/-!
# Parts of parts: the restrictions of the parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 9.3, §18.3.

Let `C` and `C₁` be parts of `B` with one floor and with compatible charts, where `C₁` lies in `C`.

* `PreChart.Part.lam_eq_zero`: the restriction of the deformation parameters to `C₁` vanishes, if the one to `C` vanishes.
* `PreChart.Part.retr_res_eq_of_lam_eq`: the restrictions of two points of the chart agree in the chart of the part, if they have the same parameters on the part and the same glued map there up to a shift.
* **`PreChart.Part.retr_res_put_res`**: the restriction of `p` to `C₁` depends only on the restriction of `p` to `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-- **A clopen set of a nodal surface which is closed under the nodes** and not empty is everything. -/
theorem _root_.GWMemoir.NodalSurface.eq_univ_of_isClopen (X : NodalSurface 0) {U : Set X.S} (hU : IsClopen U) (hn : ∀ x y, s(x, y) ∈ X.nodes → x ∈ U → y ∈ U) (hne : U.Nonempty) : U = univ := by
  have hc := X.connected
  let V : Set (Quot fun x y : X.S => s(x, y) ∈ X.nodes) := {q | Quot.lift (fun x => x ∈ U) (fun x y h => propext ⟨hn x y h, hn y x (Sym2.eq_swap ▸ h)⟩) q}
  have h1 : Quot.mk _ ⁻¹' V = U := rfl
  have h2 : IsClopen V := ⟨isQuotientMap_quot_mk.isClosed_preimage.1 (h1.symm ▸ hU.1), isQuotientMap_quot_mk.isOpen_preimage.1 (h1.symm ▸ hU.2)⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · obtain ⟨x, hx⟩ := hne
    exact absurd (show Quot.mk _ x ∈ V from hx) (by rw [h3]; exact notMem_empty _)
  · exact eq_univ_of_forall fun x => (h3.superset (mem_univ (Quot.mk _ x)) : _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [T2Space Q] {I I' I₁ : Type} [Fintype I] [Fintype I'] [Fintype I₁] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {C₁ : BuildingData H (NodedSurface.sigma Y₁)}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}

namespace PreChart.Part

variable {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} (𝔮₁ : D.Part hC₁ e₁)
  {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ) (S₁ : 𝔮₁.D'.Dom hβ) (σ : 𝔮.D'.𝓕.DefPar →L[ℝ] D.𝓕.DefPar)

include 𝔮 in
/-- **A connected surface which meets a part lies in the part.** -/
theorem piece_subset (hT : B.top = 0) {c : I} {x₀ : (Y c).S} (h : (⟨c, x₀⟩ : (NodedSurface.sigma Y).S) ∈ range e) (x : (Y c).S) : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ range e := by
  have h1 : (fun x : (Y c).S => (⟨c, x⟩ : (NodedSurface.sigma Y).S)) ⁻¹' range e = univ := by
    refine (Y c).eq_univ_of_isClopen (𝔮.part.clopen.preimage (show Continuous fun x : (Y c).S => (⟨c, x⟩ : (NodedSurface.sigma Y).S) from continuous_sigmaMk (σ := fun c => (Y c).S))) (fun x y hxy hx => ?_) ⟨x₀, h⟩
    have h2 : s((⟨c, x⟩ : (NodedSurface.sigma Y).S), ⟨c, y⟩) ∈ (NodedSurface.sigma Y).nodes := ⟨c, _, hxy, rfl⟩
    refine 𝔮.part.node _ _ ⟨h2, ?_⟩ hx
    have h3 := hB.floor_le (⟨c, x⟩ : (NodedSurface.sigma Y).S)
    have h4 := hB.floor_le (⟨c, y⟩ : (NodedSurface.sigma Y).S)
    exact (Nat.le_zero.1 (h3.trans hT.le)).trans (Nat.le_zero.1 (h4.trans hT.le)).symm
  exact h1.superset (mem_univ x)

/-- **The deformation parameters of a part of a part**: `λ₁(v) = 0`, if `λ(v) = 0`. -/
theorem lam_eq_zero (hT : B.top = 0) (hs : range e₁ ⊆ range e) {v : D.𝓕.DefPar} (hv : 𝔮.lam v = 0) : 𝔮₁.lam v = 0 := by
  funext c''
  obtain ⟨hZ₁, q₁, hq₁⟩ := 𝔮₁.defr.coh c''
  refine q₁.injective ((hq₁ v).trans (Eq.trans ?_ (map_zero q₁).symm))
  let c := 𝔮₁.emb.κ c''
  let a := (𝔮.nat c).choose (v c)
  suffices h : a = 0 by
    change (𝔮₁.emb.f c'').pullH hZ₁ a = 0
    exact (congrArg _ h).trans (map_zero ((𝔮₁.emb.f c'').pullH hZ₁))
  have h1 : ∀ x : (Y c).S, (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ range e := by
    refine 𝔮.piece_subset hT (x₀ := (𝔮₁.emb.f c'').f (Y₁ c'').nonempty.some) (hs ⟨_, 𝔮₁.emb.spec c'' _⟩)
  have h2 : ∀ b : {c' // 𝔮.emb.κ c' = c}, ∃ g : HolEmb (Y' b.1).j (Y c).j, (∀ y, (⟨c, g.f y⟩ : (NodedSurface.sigma Y).S) = e ⟨b.1, y⟩) ∧ ∃ hP : MapsTo g.f (g.f ⁻¹' (markedPieces B D.P c).Z) (markedPieces B D.P c).Z, g.pullH hP a = 0 := by
    rintro ⟨c', hc'⟩
    revert a
    generalize c = c₀ at hc'
    subst hc'
    intro a
    refine ⟨𝔮.emb.f c', fun y => (𝔮.emb.spec c' y).symm, fun y hy => hy, ?_⟩
    obtain ⟨hZ, q', hq'⟩ := 𝔮.defr.coh c'
    have h3 := (hq' v).symm.trans ((congrArg q' (congrFun hv c')).trans (map_zero q'))
    have h4 : (𝔮.emb.f c').f ⁻¹' (markedPieces B D.P (𝔮.emb.κ c')).Z = (markedPieces C 𝔮.D'.P c').Z := by
      rw [𝔮.emb.preimage_Z 𝔮.hR c', 𝔮.restr.pts]
    have h5 : ∀ Z', (𝔮.emb.f c').f ⁻¹' (markedPieces B D.P (𝔮.emb.κ c')).Z = Z' → ∀ hP : MapsTo (𝔮.emb.f c').f Z' (markedPieces B D.P (𝔮.emb.κ c')).Z, (𝔮.emb.f c').pullH hP a = 0 → (𝔮.emb.f c').pullH (fun y hy => hy) a = 0 := by
      rintro _ rfl _ h
      exact h
    exact h5 _ h4 hZ h3
  choose g hg hP h3 using h2
  have h4 := SFT.bijective_pullH g (fun x => ?_) (fun b b' y y' h => ?_) (P := (markedPieces B D.P c).Z) (fun b => rfl) hP
  · exact h4.1 ((funext h3).trans (funext fun b => (map_zero ((g b).pullH (hP b))).symm))
  · obtain ⟨⟨c', y⟩, hy⟩ := h1 x
    have h5 := (𝔮.emb.spec c' y).symm.trans hy
    have h6 : 𝔮.emb.κ c' = c := congrArg Sigma.fst h5
    exact ⟨⟨c', h6⟩, y, eq_of_heq (Sigma.mk.inj ((hg ⟨c', h6⟩ y).trans hy)).2⟩
  · have h5 : e ⟨b.1, y⟩ = e ⟨b'.1, y'⟩ := (hg b y).symm.trans ((congrArg (Sigma.mk c) h).trans (hg b' y'))
    exact Subtype.ext (congrArg Sigma.fst (𝔮.hR.emb.injective h5))

theorem lam_comp_lam (hT : B.top = 0) (hs : range e₁ ⊆ range e) (hσ : ∀ w, 𝔮.lam (σ w) = w) (v : D.𝓕.DefPar) : 𝔮₁.lam (σ (𝔮.lam v)) = 𝔮₁.lam v := by
  rw [← sub_eq_zero, ← map_sub]
  exact 𝔮.lam_eq_zero 𝔮₁ hT hs (by rw [map_sub, hσ, sub_self])

variable {S S'}

/-- **The glued map of the restriction of `p` in the chart of the part** is the glued map of `p` up to a shift. -/
theorem exists_glueAt_retr_res {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) :
    ∃ s : ℝ, ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), y ∉ C.punct → glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero ((𝔮.D'.chart S').retr (𝔮.res p)).1 y = tShift s (glueAt β D.𝓕.𝔅 L D.agrees_zero p.1 (e y)) := by
  have hd := ChartData.mem_glueDom hp
  have hgp : gluePar ((𝔮.D'.chart S').toLevel (𝔮.res p)).1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top rfl
  refine ⟨(𝔮.D'.chart S').lam 0 - (𝔮.D'.chart S').level (𝔮.res p) 0, fun y hy hy' => ?_⟩
  have h1 := ChartData.glueAt_retr hU (𝔮.sat_toLevel_res hp) 𝔮.D'.agrees_zero (fun z hz hz' => ?_) (y := y) (hgp.symm ▸ hy) hy'
  · refine h1.trans ((𝔮.glueAt_toLevel_res (S' := S') p hy hy').trans (congrArg _ ?_))
    exact 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hd hr hy hy'
  · have h2 := 𝔮.glueAt_toLevel_res (S' := S') p (hgp ▸ hz) hz'
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h2).mpr (𝔮.glueAt_res_mem hp hr (hgp ▸ hz) hz')

/-- **The restrictions of two points of the chart agree** in the chart of the part, if the points have the same parameters on the part and the same glued map there up to a shift. -/
theorem retr_res_eq_of_lam_eq {p p₁ : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hp₁ : p₁ ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) (hr₁ : ∀ m, p₁.1.1 m = 0) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) (hU₁ : 𝔮.res p₁ ∈ (𝔮.D'.chart S').retr.U)
    (ha : (𝔮.res p₁).1.2.1 = (𝔮.res p).1.2.1) (hl : 𝔮.lam p₁.2 = 𝔮.lam p.2) {c : ℝ} (hg : ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), y ∉ C.punct → glueAt β D.𝓕.𝔅 L D.agrees_zero p₁.1 (e y) = tShift c (glueAt β D.𝓕.𝔅 L D.agrees_zero p.1 (e y))) :
    (𝔮.D'.chart S').retr (𝔮.res p₁) = (𝔮.D'.chart S').retr (𝔮.res p) := by
  let X' := 𝔮.D'.chart S'
  have hE : IsEmpty (Fin C.top) := by rw [𝔮.top]; infer_instance
  have hi := isEmpty_ifacePair hC 𝔮.top
  have hgp : gluePar (𝔮.res p₁).1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top ha
  have hgp' : gluePar (X'.retr (𝔮.res p)).1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top rfl
  obtain ⟨s, hs⟩ := 𝔮.exists_glueAt_retr_res (S' := S') hp hr hU
  obtain ⟨s₁, hs₁⟩ := 𝔮.exists_glueAt_retr_res (S' := S') hp₁ hr₁ hU₁
  have hF : ∀ x x' : X'.Sp 0, x.1.1 = x'.1.1 := fun x x' => funext fun m => hE.elim m
  refine (ChartData.eq_of_glued (X'.retr.apply_mem_retract hU) (X'.retr.apply_mem_retract hU₁) 𝔮.D'.agrees_zero hl ?_ (fun z => hi.elim z) (c := fun _ => c + s₁ - s) (fun i _ => by rw [hF (X'.retr (𝔮.res p₁)) (X'.retr (𝔮.res p))]) ?_).1
  · exact fun e => glPar_floor (hC := hC) 𝔮.top (x' := (X'.retr (𝔮.res p₁)).1) (x := (X'.retr (𝔮.res p)).1) ha e
  · intro y hy hy'
    have hy : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := hgp' ▸ hy
    refine (hs₁ y (hgp ▸ hy) hy').trans ((congrArg (tShift s₁) (hg y hy hy')).trans (Eq.trans ?_ (congrArg (tShift (c + s₁ - s)) (hs y hy hy')).symm))
    refine Prod.ext ?_ rfl
    simp only [tShift]
    ring

/-- The restriction as a map from the chart to the chart of the part. -/
def rho (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ) (p : (D.chart S).Sp 0) : (𝔮.D'.chart S').Sp 0 := (𝔮.D'.chart S').retr (𝔮.res p)

/-- The insertion of the parameters of a part as a map to the chart. -/
def ext (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ) (q : (𝔮.D'.chart S').Sp 0) : (D.chart S).Sp 0 := (D.chart S).retr (𝔮.put σ q)

/-- The nodal pairs of a part of the part `C` belong to `C`. -/
theorem exists_resNode (hs : range e₁ ⊆ range e) (z : FloorNode C₁) : ∃ z' : FloorNode C, 𝔮.agree.resNode z' = 𝔮₁.agree.resNode z := by
  obtain ⟨z, h1, h2⟩ := z
  induction z using Sym2.ind with
  | _ y y' =>
    obtain ⟨x, hx⟩ := hs ⟨y, rfl⟩
    obtain ⟨x', hx'⟩ := hs ⟨y', rfl⟩
    have h3 : ∀ w v, e w = e₁ v → v ∉ C₁.punct → w ∉ C.punct := fun w v h h4 h5 => h4 ((𝔮₁.hR.punct v).1 (h ▸ (𝔮.hR.punct w).2 h5))
    refine ⟨⟨s(x, x'), (𝔮.agree.nodes x x').1 ?_, fun w hw => ?_⟩, Subtype.ext ?_⟩
    · rw [hx, hx']; exact (𝔮₁.agree.nodes y y').2 h1
    · rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact h3 _ y hx (h2 y (Sym2.mem_mk_left _ _))
      · exact h3 _ y' hx' (h2 y' (Sym2.mem_mk_right _ _))
    · change s(e x, e x') = s(e₁ y, e₁ y')
      rw [hx, hx']

/-- **The restriction of `p` to a part of the part `C`** depends only on the restriction of `p` to `C`. -/
theorem rho_ext_rho (hT : B.top = 0) (hs : range e₁ ⊆ range e) (hσ : ∀ w, 𝔮.lam (σ w) = w) {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) (hU₁ : 𝔮₁.res p ∈ (𝔮₁.D'.chart S₁).retr.U)
    (hV : 𝔮.put σ (𝔮.rho S S' p) ∈ (D.chart S).retr.U) (hV₁ : 𝔮₁.res (𝔮.ext σ S S' (𝔮.rho S S' p)) ∈ (𝔮₁.D'.chart S₁).retr.U) :
    𝔮₁.rho S S₁ (𝔮.ext σ S S' (𝔮.rho S S' p)) = 𝔮₁.rho S S₁ p := by
  have hE : IsEmpty (Fin B.top) := by rw [hT]; infer_instance
  have hr : ∀ (p : (D.chart S).Sp 0) m, p.1.1 m = 0 := fun p m => hE.elim m
  have hq : 𝔮.rho S S' p ∈ (𝔮.D'.chart S').O := (𝔮.D'.chart S').retr.apply_mem_retract hU
  obtain ⟨hd, hg⟩ := 𝔮.glueAt_retr_put S S' σ hσ hq hV
  have hpd := ChartData.mem_glueDom hp
  obtain ⟨s, hs'⟩ := 𝔮.exists_glueAt_retr_res (S' := S') hp (hr p) hU
  refine 𝔮₁.retr_res_eq_of_lam_eq hp ((D.chart S).retr.apply_mem_retract hV) (hr _) (hr _) hU₁ hV₁ ?_ ?_ (c := s) fun y hy hy' => ?_
  · funext z
    obtain ⟨z', hz'⟩ := 𝔮.exists_resNode 𝔮₁ hs z
    change 𝔮.agree.extA (𝔮.rho S S' p).1.2.1 (𝔮₁.agree.resNode z) = p.1.2.1 (𝔮₁.agree.resNode z)
    rw [← hz']
    exact 𝔮.agree.extA_resNode _ z'
  · change 𝔮₁.lam (σ (𝔮.lam p.2)) = 𝔮₁.lam p.2
    exact 𝔮.lam_comp_lam 𝔮₁ σ hT hs hσ p.2
  · obtain ⟨x, hx⟩ := hs ⟨y, rfl⟩
    have h1 : e₁ y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) := ((𝔮₁.glueEmb hpd (hr p)).mem_dom_iff y).2 hy
    have h2 : e₁ y ∉ B.punct := fun h => hy' ((𝔮₁.hR.punct y).1 h)
    rw [← hx] at h1 h2 ⊢
    have h3 : x ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := ((𝔮.glueEmb hpd (hr p)).mem_dom_iff x).1 h1
    have h4 : x ∉ C.punct := fun h => h2 ((𝔮.hR.punct x).2 h)
    have h5 : (𝔮.res (𝔮.put σ (𝔮.rho S S' p))).1 = (𝔮.rho S S' p).1 := congrArg Prod.fst (𝔮.res_put σ hσ _)
    have h6 : x ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res (𝔮.put σ (𝔮.rho S S' p))).1) := by
      have h8 : gluePar (𝔮.res (𝔮.put σ (𝔮.rho S S' p))).1 = gluePar (𝔮.res p).1 := (congrArg gluePar h5).trans (gluePar_floor 𝔮.top rfl)
      exact h8.symm ▸ h3
    have h7 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hd (hr _) h6 h4
    refine (hg _ (((𝔮.glueEmb hd (hr _)).mem_dom_iff x).2 h6) h2).trans (h7.symm.trans (Eq.trans ?_ (hs' x h3 h4)))
    exact congrArg (fun q => glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero q x) h5

/-- The restriction of the insertion is the identity. -/
theorem rho_ext (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.chart S').Sp 0} (hq : q ∈ (𝔮.D'.chart S').O) (hV : 𝔮.put σ q ∈ (D.chart S).retr.U) (hV₁ : 𝔮.res (𝔮.ext σ S S' q) ∈ (𝔮.D'.chart S').retr.U) : 𝔮.rho S S' (𝔮.ext σ S S' q) = q :=
  𝔮.retr_res_retr_put_self S S' σ hσ hq hV hV₁

end PreChart.Part

end SFT
