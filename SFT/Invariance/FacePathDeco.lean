import SFT.Invariance.FaceMatching

/-!
# Decorations of the floors along the germ in a face

Eliashberg–Givental–Hofer, Introduction to Symplectic Field Theory (math/0010059), 1.6–1.8; Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), Lectures 8.1 and 14.

* `ChartTriv.Par`: decorations over two objects of a chart which are images of one decoration at the centre. **`ChartTriv.exists_aut_par`**: this is compatible with automorphisms, if one of the objects lies over the centre.
* `FaceSetup.top_bldb`, **`FaceSetup.notTrivial_bldb`**: the buildings over the parts have one floor and no trivial cylinder.
* **`FaceSetup.exists_matching_germ`**: let the building over `x` be joined from `v` and `u`, with fitting decorations. Then the buildings over the points `g(w)` with standard trivial cylinders are joined from the buildings over `g_{b_v}(w)`, `g_{b_u}(w)`, the transported decorations fit, and the sign and the orbits at the free ends are
the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building StrongBundle MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

/-! ## 1. Decorations at two objects of a chart -/

namespace ChartTriv

variable {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) {y y' y'' : a.S.A.Obj}

/-- **`d` over `y` and `d'` over `y'` belong together**: they are images of one decoration of the building at the centre of the chart, up to positive factors at the markers. -/
def Par (d : Deco bp (T.bld y)) (d' : Deco bp (T.bld y')) : Prop :=
  ∃ (e₀ : NumDeco bp (_root_.SFT.bld T.i.X.hB)) (e : NumDeco bp (T.bld y)) (e' : NumDeco bp (T.bld y')), e.toDeco = d ∧ e'.toDeco = d' ∧ (decoMap bp (T.pt y).2).Rel e₀ e ∧ (decoMap bp (T.pt y').2).Rel e₀ e'

variable {T}

theorem Par.symm {d : Deco bp (T.bld y)} {d' : Deco bp (T.bld y')} (h : T.Par d d') : T.Par d' d := by
  obtain ⟨e₀, e, e', h1, h2, h3, h4⟩ := h
  exact ⟨e₀, e', e, h2, h1, h4, h3⟩

variable (T y') in
theorem exists_par (d : Deco bp (T.bld y)) : ∃ d' : Deco bp (T.bld y'), T.Par d d' := by
  obtain ⟨e₀, h⟩ := (decoMap bp (T.pt y).2).exists_rel' d.num
  obtain ⟨e', h'⟩ := (decoMap bp (T.pt y').2).exists_rel e₀
  exact ⟨e'.toDeco, e₀, d.num, e', rfl, rfl, h, h'⟩

/-- The orbits at the free ends, in their order, are the same. -/
theorem Par.orbits {d : Deco bp (T.bld y)} {d' : Deco bp (T.bld y')} (h : T.Par d d') : d'.N.map (T.bld y').data.orbit = d.N.map (T.bld y).data.orbit ∧ d'.P.map (T.bld y').data.orbit = d.P.map (T.bld y).data.orbit := by
  obtain ⟨e₀, e, e', rfl, rfl, h3, h4⟩ := h
  have key : ∀ (p : T.i.X.O) (l : List _), (∀ x ∈ l, (_root_.SFT.bld T.i.X.hB).IsFree x) → (l.map (decoMap bp p.2).f).map (glued p.1 p.2).data.orbit = l.map (_root_.SFT.bld T.i.X.hB).data.orbit := fun p l hl => by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => (decoMap bp p.2).orbit x (hl x hx)
  constructor
  · rw [h3.1, h4.1]
    exact (key _ _ fun x hx => Or.inr ((e₀.memN x).1 hx)).trans (key _ _ fun x hx => Or.inr ((e₀.memN x).1 hx)).symm
  · rw [h3.2.1, h4.2.1]
    exact (key _ _ fun x hx => Or.inl ((e₀.memP x).1 hx)).trans (key _ _ fun x hx => Or.inl ((e₀.memP x).1 hx)).symm

/-- **The automorphisms.** Let `y` lie over the centre of the chart. For every object `y'` of the chart and every automorphism `g` of the building over `y'` there is an automorphism `g₀` of the building over `y` such that `d ∘ g₀` and `d' ∘ g` belong together if `d` and `d'` do. -/
theorem exists_aut_par (hy : (T.pt y).1 = T.i.X.center) (g : Building.Iso (T.bld y') (T.bld y')) :
    ∃ g₀ : Building.Iso (T.bld y) (T.bld y), ∀ (d : Deco bp (T.bld y)) (d' : Deco bp (T.bld y')), T.Par d d' → T.Par (d.map g₀) (d'.map g) := by
  obtain ⟨f, e, hf⟩ := T.i.full _ _ (T.pt y').2 (T.pt y').2 g
  have e0 : (T.pt y).1 = ChartData.act f (T.pt y).1 := by rw [hy, act_center]
  refine ⟨famIso f (T.pt y).2 (T.pt y).2 e0, fun d d' h => ?_⟩
  obtain rfl : g = famIso f (T.pt y').2 (T.pt y').2 e := Building.Iso.ext (NodedSurface.Iso.ext fun ζ => by
    obtain ⟨z, hz, rfl⟩ := T.i.X.exists_pr _ ζ
    exact (hf z hz).trans (famIso_pr f _ _ e hz).symm)
  obtain ⟨e₀, e₁, e₂, rfl, rfl, h3, h4⟩ := h
  obtain ⟨e₀', -, h0⟩ := exists_mapNum f e₀
  have key : ∀ (p : T.i.X.O) (ep : p.1 = ChartData.act f p.1) (e₁ : NumDeco bp (glued p.1 p.2)), (decoMap bp p.2).Rel e₀ e₁ → ∃ e₁' : NumDeco bp (glued p.1 p.2), e₁'.toDeco = e₁.toDeco.map (famIso f p.2 p.2 ep) ∧ (decoMap bp p.2).Rel e₀' e₁' := fun p ep e₁ h => by
    obtain ⟨e₁', k1, k2⟩ := exists_mapNum (famIso f p.2 p.2 ep) e₁
    refine ⟨e₁', k1, (DecoMap.map_mk_iff _).1 ?_⟩
    have k3 := transport_act (bp := bp) f p.2 p.2 ep e₀.cls
    rw [h0, show transport bp p.2 e₀.cls = e₁.cls from (DecoMap.map_mk_iff _).2 h, k2] at k3
    exact k3.symm
  obtain ⟨u, u1, u2⟩ := key (T.pt y) e0 e₁ h3
  obtain ⟨u', u1', u2'⟩ := key (T.pt y') e e₂ h4
  exact ⟨e₀', u, u', u1, u1', u2, u2'⟩

end ChartTriv

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥] {ι : Type} [Fintype ι] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U)
  (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

theorem top_bldb (b : 𝒥) (y : a.S.A.Obj) : ((F.Tb b).bld y).data.top = 0 := top_glued b ((F.Tb b).pt y)

/-- The buildings over the parts have no trivial cylinder, along the germ. -/
theorem notTrivial_bldb (b : 𝒥) {w : F.X.Var 0} (hw : w ∈ U) (z) : ¬ ((F.Tb b).bld ((F.germ G Λ).ptb b w)).data.IsTrivialCyl z := (near_germ G Λ hw).notTrivial b z

include G in
/-- The points of the charts at `x` and at the points `x_b` belong together. -/
theorem near_center : F.Near (F.T.pt (a.S.A.X.PObj.levelVal 1 x)) fun b => (F.Tb b).pt (a.S.A.X.PObj.levelVal 1 (F.xb b)) := by
  have h := near_germ G (ι := Empty) 0 G.zero_mem
  have e1 : F.T.pt ((F.germ G (ι := Empty) 0).pt 0) = F.T.pt (a.S.A.X.PObj.levelVal 1 x) := Subtype.ext ((pt_pt G _ G.zero_mem).trans (F.X.var_zero.trans (congrArg Subtype.val F.pt_center).symm))
  have e2 : (fun b => (F.Tb b).pt ((F.germ G (ι := Empty) 0).ptb b 0)) = fun b => (F.Tb b).pt (a.S.A.X.PObj.levelVal 1 (F.xb b)) := funext fun b => Subtype.ext ((ptb_ptb G _ b G.zero_mem).trans ((F.germ G (ι := Empty) 0).gb_zero b))
  exact Eq.mp (congrArg₂ F.Near e1 e2) h

/-- **The decorations at the points of the germ.** Let the building over `x` be joined from `v` (below) and `u` (above) by `M`, and let `d`, `d'` be decorations which fit to `M`. There are isomorphisms `f_v`, `f_u` of `v`, `u` with the buildings over `x_{bv}`, `x_{bu}` such that for every `w ∈ U` for which the trivial
cylinders over `g(w)` are standard, every decoration `d₁` over `g_{bv}(w)` which belongs to `f_v ∘ d` and every `d₁'` over `g_{bu}(w)` which belongs to `f_u ∘ d'`, there is a matching `M₁` with: the building over `g(w)` is joined by `M₁` from the buildings over the parts, `d₁` and `d₁'` fit to `M₁`, and the sign
and the orbits at the free ends are the same. -/
theorem exists_matching_germ {bv bu : 𝒥} (hall : ∀ b, b = bu ∨ b = bv) (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1) (h1 : F.B.top = 1)
    {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (M : PMatching v u)
    (f : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) (d : Deco bp v) (d' : Deco bp u) (hd : Fits M d d') :
    ∃ (fv : Building.Iso v ((F.Tb bv).bld (a.S.A.X.PObj.levelVal 1 (F.xb bv)))) (fu : Building.Iso u ((F.Tb bu).bld (a.S.A.X.PObj.levelVal 1 (F.xb bu)))),
      ∀ w ∈ U, (F.T.bld ((F.germ G Λ).pt w)).CylHolomorphic → ∀ (d₁ : Deco bp ((F.Tb bv).bld ((F.germ G Λ).ptb bv w))) (d₁' : Deco bp ((F.Tb bu).bld ((F.germ G Λ).ptb bu w))), (F.Tb bv).Par (d.map fv) d₁ → (F.Tb bu).Par (d'.map fu) d₁' →
        ∃ M₁ : PMatching ((F.Tb bv).bld ((F.germ G Λ).ptb bv w)) ((F.Tb bu).bld ((F.germ G Λ).ptb bu w)),
          Nonempty (Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt (top_bldb bv _) (top_bldb bu _) M₁) (F.T.bld ((F.germ G Λ).pt w))) ∧ Fits M₁ d₁ d₁' ∧ (∀ par, faceSign M₁ d₁ d₁' par = faceSign M d d' par) ∧
            (freeNeg M₁ d₁').map ((F.Tb bu).bld ((F.germ G Λ).ptb bu w)).data.orbit = (freeNeg M d').map u.data.orbit ∧ d₁.N.map ((F.Tb bv).bld ((F.germ G Λ).ptb bv w)).data.orbit = d.N.map v.data.orbit ∧
              d₁'.P.map ((F.Tb bu).bld ((F.germ G Λ).ptb bu w)).data.orbit = d'.P.map u.data.orbit ∧ (freePos M₁ d₁).map ((F.Tb bv).bld ((F.germ G Λ).ptb bv w)).data.orbit = (freePos M d).map v.data.orbit := by
  have hi : Injective F.𝔓.i := fun b b' h => by
    have h2 := congrArg Fin.val h
    rcases hall b with rfl | rfl <;> rcases hall b' with rfl | rfl
    · rfl
    · omega
    · omega
    · rfl
  have N := near_center G
  have hc : NoCylPart (_root_.SFT.bld F.hB) := by
    have h2 := (noCylPart_join (hv := hv) (hu := hu) nv nu M).iso f
    have h3 : NoCylPart (F.X.glued F.X.center F.X.center_mem) := by
      have h4 : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → NoCylPart (F.X.glued p.1 p.2) → NoCylPart (F.X.glued F.X.center F.X.center_mem) := by rintro p rfl h; exact h
      exact h4 _ F.pt_center h2
    obtain ⟨Ψ, -⟩ := F.X.exists_isoCenter
    exact h3.iso Ψ.symm
  obtain ⟨fv, fu, M', hM', hJ⟩ := N.exists_joined iv iu hi nv nu f
  have hf := hd.map hM'
  have i0 : EndIndex M d d' id id M.Joins d.P d.N d'.P d'.N := ⟨injective_id, injective_id, (List.map_id _).symm, (List.map_id _).symm, (List.map_id _).symm, (List.map_id _).symm, fun _ _ => Iff.rfl⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := i0.congr (i0.map hM') (fun s => fv.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt s) fun t => fu.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt t
  refine ⟨fv, fu, ?_⟩
  rintro w hw hh _ _ ⟨e₀, e, e₁, he, rfl, r1, r2⟩ ⟨e₀', e', e₁', he', rfl, r1', r2'⟩
  simp only [← he, ← he'] at hf k1 k2 k3 k4 k5
  obtain ⟨M₁, ⟨Φ, -⟩, h2, h3, h4, h5, h6, h7⟩ := N.exists_matching (near_germ G Λ hw) hi iv iu h1 hc hh hJ r1 r1' r2 r2' hf
  exact ⟨M₁, ⟨Φ⟩, h2, fun par => (h3 par).trans (k1 par), h4.trans k2, h5.trans k3, h6.trans k4, h7.trans k5⟩

end FaceSetup

end SFT
