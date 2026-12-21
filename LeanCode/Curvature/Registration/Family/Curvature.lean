import Curvature.Registration.Family.Curvature.Jet
import Curvature.Registration.Family.Physical.Vacuum

/-!
# Observer lengths on the registered caps

Lemma 125.14 (`st:fd188-2:caps`), Steps 1 and 3. Transport all
ambient slots and the observer through the same linear isometry.
For a point over an original leaf the resulting physical length is
exactly its length at registration scale with that leaf's observer.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.FamilyGeometry
open Harmonic (X)
open Temporal (Model)
local notation "A" => 𝓡∂ 4

variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)
    {z : Model} {u : Model}

theorem reference_unit (_hz : z ∈ G.domain) (hu : R.coordMetric z u u = -1) :
    R.g (R.Y z) (R.frame z.1 z.2 u) (R.frame z.1 z.2 u) = -1 := hu

theorem physical_unit (hz : z ∈ G.domain) (hu : R.coordMetric z u u = -1) :
    ((W.r^2)⁻¹ • W.g) (G.Φ z).val (G.physicalD z u) (G.physicalD z u) = -1 :=
  (G.physical_metric hz u u).trans hu

theorem physicalObserver (hz : z ∈ G.domain) (k : ℕ) {u : Model}
    (hu : R.coordMetric z u u = -1) :
    (W.dev.space.slab.metric.rescale W.scale).observerNorm (G.physical_unit hz hu)
      ((W.dev.space.slab.metric.rescale W.scale).jetTensor k (G.Φ z).val) =
    R.C.metric.observerNorm (G.reference_unit hz hu) (R.C.metric.jetTensor k (R.Y z)) := by
  let p := (G.Φ z).val
  let q := R.Y z
  letI := tangent_finite W.I p
  letI := tangent_finite A q
  let g := W.dev.space.slab.metric.rescale W.scale
  obtain ⟨L,hL⟩ := G.physicalD_invertible hz
  obtain ⟨E,hE⟩ := R.coord_invertible (G.domain_sub hz)
  let P : TangentSpace W.I p ≃ₗ[ℝ] TangentSpace A q :=
    L.toLinearEquiv.symm.trans E.toLinearEquiv
  have he (v : Model) : P (G.physicalD z v) = R.frame z.1 z.2 v := by
    change E (L.symm (G.physicalD z v)) = _
    rw [← hL]
    exact (congrArg E (L.symm_apply_apply v)).trans (DFunLike.congr_fun hE v)
  have hi (v w : TangentSpace W.I p) :
      (((W.r^2)⁻¹ • W.g) p).toBilinForm v w =
        (R.g q).toBilinForm (P v) (P w) := by
    obtain ⟨v,rfl⟩ := (G.physicalD_invertible hz).surjective v
    obtain ⟨w,rfl⟩ := (G.physicalD_invertible hz).surjective w
    rw [he,he]
    exact G.physical_metric hz v w
  have hj (v : Fin (4+k) → TangentSpace W.I p) :
      g.jet k p v = R.C.metric.jet k q (fun i => P (v i)) := by
    choose w hw using fun i => (G.physicalD_invertible hz).surjective (v i)
    rw [← funext hw]
    simp_rw [he]
    exact G.physicalJet hz k w
  obtain ⟨b,hb⟩ := g.frame p
  let c := finBasis ℝ (TangentSpace W.I p)
  let d := finBasis ℝ (TangentSpace A q)
  have H := hb.observer_contract_map (g.symm p) (G.physical_unit hz hu) hi c d
    («A» := (g.jet k p).toMultilinearMap) (B := (R.C.metric.jet k q).toMultilinearMap) hj
  rw [he] at H
  apply congrArg Real.sqrt
  change g.observerSquared (G.physical_unit hz hu) (g.jetTensor k p) =
    R.C.metric.observerSquared (G.reference_unit hz hu) (R.C.metric.jetTensor k q)
  rw [g.observerSquared_covariant _ c,R.C.metric.observerSquared_covariant _ d,
    SmoothMetric.jetTensor,SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact H

private theorem observer_congr {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {g : BilinearField I M} (hg : IsLorentzian I g) (k : ℕ) {p q : M}
    {v : TangentSpace I p} {w : TangentSpace I q}
    (hv : g p v v = -1) (hw : g q w w = -1) (he : p = q) (h : v = w) :
    hg.observerNorm hv (hg.jetTensor k p) = hg.observerNorm hw (hg.jetTensor k q) := by
  subst q
  subst w
  rfl

theorem observer_on_leaf (hz : z ∈ G.domain) (k : ℕ) {u : Model}
    (hu : R.coordMetric z u u = -1) (s : W.J) (x : W.Original s)
    (he : (G.Φ z).val = x.val)
    (hn : G.physicalD z u = W.r • Curvature.normal W.I W.g W.t x.val) :
    (W.scaledLeaf s W.scale).WLength k x =
    R.C.metric.observerNorm (G.reference_unit hz hu) (R.C.metric.jetTensor k (R.Y z)) :=
  (observer_congr (W.dev.space.slab.metric.rescale W.scale) k
    (G.physical_unit hz hu) ((W.scaledLeaf s W.scale).unit x) he hn).symm.trans
      (G.physicalObserver hz k hu)

end Curvature.Registration.FamilyGeometry
