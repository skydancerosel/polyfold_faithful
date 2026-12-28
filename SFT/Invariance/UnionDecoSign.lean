import SFT.Invariance.BlockSignPath
import SFT.Invariance.FacePathDeco
import SFT.Invariance.UnionOrder
import SFT.Invariance.BlockExp

/-!
# The sign at a block for decorations which belong together

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

* `Deco.Eqv d d'`: the same lists of the free ends, and the same markers up to positive factors.
* `ChartTriv.par_congr`: if `d`, `d'` belong together and `d₁`, `d₁'` belong together, then `d ∼ d₁` implies `d' ∼ d₁'`. `ChartTriv.exists_par_family`.
* **`blockSignOf_conjOp`**: the morphisms carry the sign for an operator which is onto with a kernel of dimension `m`.
* `faceSign_empty_congr`: the sign of the empty matching depends only on the orbits at the ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

universe u

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

section Eqv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {k : ℕ} {o : OrbitsStar H → ℝ} {bp : orbits H → Q} {α β : Building H k o}

/-! ## 1. Decorations up to positive factors -/

/-- **The same lists of the free ends, and the same markers up to positive factors.** -/
def Building.Deco.Eqv (d d' : Deco bp α) : Prop := d'.N = d.N ∧ d'.P = d.P ∧ ∀ x, α.IsFree x → ∃ r : ℝ, 0 < r ∧ d'.ray x = r • d.ray x

theorem Building.Deco.Eqv.refl (d : Deco bp α) : d.Eqv d := ⟨rfl, rfl, fun _ _ => ⟨1, one_pos, (one_smul _ _).symm⟩⟩

theorem Building.Deco.Eqv.symm {d d' : Deco bp α} (h : d.Eqv d') : d'.Eqv d := ⟨h.1.symm, h.2.1.symm, fun x hx => by
  obtain ⟨r, hr, e⟩ := h.2.2 x hx
  exact ⟨r⁻¹, inv_pos.2 hr, by rw [e, inv_smul_smul₀ hr.ne']⟩⟩

theorem Building.Deco.Eqv.trans {d d' d'' : Deco bp α} (h : d.Eqv d') (h' : d'.Eqv d'') : d.Eqv d'' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun x hx => by
  obtain ⟨r, hr, e⟩ := h.2.2 x hx
  obtain ⟨r', hr', e'⟩ := h'.2.2 x hx
  exact ⟨r' * r, mul_pos hr' hr, by rw [e', e, mul_smul]⟩⟩

theorem Building.NumDeco.Same.eqv {d d' : NumDeco bp α} (h : d.Same d') : d.toDeco.Eqv d'.toDeco := ⟨h.1, h.2.1, h.2.2.2⟩

theorem Building.DecoMap.Rel.eqv_right {F : DecoMap bp α β} {d e : NumDeco bp α} {d' e' : NumDeco bp β} (h : F.Rel d d') (h' : F.Rel e e') (h1 : d.toDeco.Eqv e.toDeco) : d'.toDeco.Eqv e'.toDeco := by
  refine ⟨h'.1.trans ((congrArg (List.map F.f) h1.1).trans h.1.symm), h'.2.1.trans ((congrArg (List.map F.f) h1.2.1).trans h.2.1.symm), fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := F.exists_isFree hy
  obtain ⟨r, hr, e1⟩ := h.2.2.2 x hx
  obtain ⟨r', hr', e2⟩ := h'.2.2.2 x hx
  obtain ⟨s, hs, e3⟩ := h1.2.2 x hx
  exact ⟨r' * (s * r⁻¹), mul_pos hr' (mul_pos hs (inv_pos.2 hr)), by rw [e2, e1, e3, map_smul, mul_smul, mul_smul, inv_smul_smul₀ hr.ne']⟩

theorem Building.DecoMap.Rel.eqv_left {F : DecoMap bp α β} {d e : NumDeco bp α} {d' e' : NumDeco bp β} (h : F.Rel d d') (h' : F.Rel e e') (h1 : d'.toDeco.Eqv e'.toDeco) : d.toDeco.Eqv e.toDeco := by
  refine ⟨list_map_injOn F.injFree (fun x hx => Or.inr ((e.memN x).1 hx)) (fun x hx => Or.inr ((d.memN x).1 hx)) (h'.1.symm.trans (h1.1.trans h.1)),
    list_map_injOn F.injFree (fun x hx => Or.inl ((e.memP x).1 hx)) (fun x hx => Or.inl ((d.memP x).1 hx)) (h'.2.1.symm.trans (h1.2.1.trans h.2.1)), fun x hx => ?_⟩
  obtain ⟨r, hr, e1⟩ := h.2.2.2 x hx
  obtain ⟨r', hr', e2⟩ := h'.2.2.2 x hx
  obtain ⟨s, hs, e3⟩ := h1.2.2 _ (F.isFree hx)
  refine ⟨r'⁻¹ * (s * r), mul_pos (inv_pos.2 hr') (mul_pos hs hr), (F.bij x hx).1 ?_⟩
  rw [map_smul, mul_smul, mul_smul, ← e1, ← e3, e2, inv_smul_smul₀ hr'.ne']

end Eqv

section Par

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {x₀ : a.S.A.Obj} {T : ChartTriv a x₀} {y y' : a.S.A.Obj}

theorem ChartTriv.par_congr {d : Deco bp (T.bld y)} {d₁ : Deco bp (T.bld y)} {d' : Deco bp (T.bld y')} {d₁' : Deco bp (T.bld y')} (h : T.Par d d') (h₁ : T.Par d₁ d₁') (h0 : d.Eqv d₁) : Deco.Eqv (bp := bp) d' d₁' := by
  obtain ⟨e₀, e, e', rfl, rfl, h3, h4⟩ := h
  obtain ⟨f₀, f, f', rfl, rfl, k3, k4⟩ := h₁
  exact h4.eqv_right k4 (h3.eqv_left k3 h0)

/-- **Decorations over a family of objects which belong together**, and to a given one. -/
theorem ChartTriv.exists_par_family {ι : Type*} (d : Deco bp (T.bld y)) (z : ι → a.S.A.Obj) : ∃ d' : ∀ i, Deco bp (T.bld (z i)), (∀ i, T.Par d (d' i)) ∧ ∀ i j, T.Par (d' i) (d' j) := by
  obtain ⟨e₀, h⟩ := (decoMap bp (T.pt y).2).exists_rel' d.num
  choose e' h' using fun i => (decoMap bp (T.pt (z i)).2).exists_rel e₀
  exact ⟨fun i => (e' i).toDeco, fun i => ⟨e₀, d.num, e' i, rfl, rfl, h, h' i⟩, fun i j => ⟨e₀, e' i, e' j, rfl, rfl, h' i, h' j⟩⟩

theorem ChartTriv.par_refl (d : Deco bp (T.bld y)) : T.Par d d := by
  obtain ⟨e₀, h⟩ := (decoMap bp (T.pt y).2).exists_rel' d.num
  exact ⟨e₀, d.num, d.num, rfl, rfl, h, h⟩

end Par

/-! ## 2. The signs -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {m : ℕ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-- The dimension of the oriented kernel of an operator which is onto. -/
theorem _root_.Polyfold.SBLocalization.linOr_dim_eq_finrank {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (h : Polyfold.SBLocalization.Reads p L S) (hL : Surjective L) : (linOr hf hys o L).dim = Module.finrank ℝ (LinearMap.ker L) := by
  have h1 := h.surjective hL
  rw [linOr_eq hf hys o p hS h, linOrTangent, dif_pos h1]
  change Module.finrank ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = _
  obtain ⟨κ, -⟩ := h.exists_kerEquiv
  exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm.trans κ.finrank_eq.symm

variable {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {o : DecoOrientation hF bp}

theorem blockSignOf_congr {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} {d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))} (h : o x T d hys = o x T' d' hys) (L : Op R x) :
    blockSignOf hΦ o x T d L = blockSignOf hΦ o x T' d' L := by
  unfold blockSignOf
  rw [dif_pos hys, dif_pos hys, h]

variable {hsec : R.S.A.B.HasScPlusSectionsThrough}

/-- The change of the trivialization. -/
theorem IsLawful.blockSignOf_unit (ho : IsLawful hsec par o) {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} {d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))}
    (h : Deco.Along (ChartTriv.morIso (T := T) (T' := T') (R.S.A.X.unit (R.S.A.X.PObj.levelVal 1 x)) (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) T.mem T'.mem) d d') (L : Op R x) : blockSignOf hΦ o x T' d' L = blockSignOf hΦ o x T d L := by
  refine blockSignOf_congr hΦ hys ?_ L
  rw [← ho.act T T' _ (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) d d' hys hys h]
  exact R.S.A.E.orMor_unit hF hsec rfl _ _ hys ▸ rfl

/-- Equivalent decorations have the same sign. -/
theorem IsLawful.blockSignOf_eqv (ho : IsLawful hsec par o) {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} (h : d.Eqv d') (L : Op R x) :
    blockSignOf hΦ o x T d' L = blockSignOf hΦ o x T d L := by
  refine ho.blockSignOf_unit hΦ hys ?_ L
  rw [ChartTriv.morIso_unit]
  exact Deco.Along.refl_iff.2 ⟨h.1, h.2.1, h.2.2⟩

/-- **The morphisms carry the sign**, for an operator which is onto with a kernel of dimension `m`. -/
theorem blockSignOf_conjOp (ho : IsLawful hsec par o) {x x' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')} (φ : R.S.A.Mor) (hφ : φ ∈ R.S.A.X.PMor.levelSet 1)
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 x' = R.S.A.X.tgt φ) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))}
    {d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x'))} (h : Deco.Along (ChartTriv.morIso (T := T) (T' := T') φ hx.symm hy.symm T.mem T'.mem) d d') {L : Op R x} {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} (hL : ∃ S ∈ p.linSet R.F, Polyfold.SBLocalization.Reads p L S)
    (h1 : Surjective L) (h2 : Module.finrank ℝ (LinearMap.ker L) = m) : blockSignOf hΦ o x' T' d' (conjOp φ hφ hx hy L) = blockSignOf hΦ o x T d L := by
  have hc := linOr_conjOp hF hsec φ hφ hx hy hys hys' (o x T d hys) L
  rw [ho.act T T' φ hx.symm hy.symm d d' hys hys' h] at hc
  obtain ⟨S, hS, hr⟩ := hL
  have h3 : (linOr hF.2 hys (o x T d hys) L).dim = m := (Polyfold.SBLocalization.linOr_dim_eq_finrank hF.2 hys _ hS hr h1).trans h2
  have hdim : (linOr hF.2 hys' (o x' T' d' hys') (conjOp φ hφ hx hy L)).dim = (linOr hF.2 hys (o x T d hys) L).dim := by rw [hc]; rfl
  rw [(MarkedPerturbation.blockSignOf_eq (T := T) (d := d) hΦ o hys L).1 h3, (MarkedPerturbation.blockSignOf_eq (T := T') (d := d') hΦ o hys' (conjOp φ hφ hx hy L)).1 (hdim.trans h3), hc]
  exact frameDeg_push (dMark_tangentMor hΦ φ) h3

/-- The sign of the empty matching depends only on the orbits at the ends. -/
theorem faceSign_empty_congr {v u v' u' : Building H 3 (δ.δ 0).δ} {d : Deco bp v} {d' : Deco bp u} {e : Deco bp v'} {e' : Deco bp u'} (h : e.P.map v'.data.orbit = d.P.map v.data.orbit) (h' : e'.N.map u'.data.orbit = d'.N.map u.data.orbit) :
    faceSign (emptyMatching v' u') e e' par = faceSign (emptyMatching v u) d d' par := by
  have key : ∀ {β : Building H 3 (δ.δ 0).δ} (l : List β.dom.S), Weyl.wpar (Building.ptPar par β) l = ((l.map β.data.orbit).map (opar par)).sum := fun {β} l => by
    unfold Weyl.wpar
    rw [List.map_map]
    rfl
  rw [faceSign_empty, faceSign_empty, key, key, key, key, h, h']

end SFT
