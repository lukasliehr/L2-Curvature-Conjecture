import Curvature.Geometry.RicciFrames
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Algebra.ThreeDimensional

/-!
# Curvature in Riemannian dimension three

`st:harmonic-a:three-curvature`. The finite three-dimensional array
identity supplies the formula in an orthonormal frame. Multilinear
extension gives it on arbitrary tangent vectors, in particular on
the coordinate vectors of any chart.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Curvature

namespace ThreeCurvature

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The metric and Ricci combination with the indicated order of slots. -/
def expression (g r : LinearMap.BilinForm ℝ V) (s : ℝ) :
    MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ where
  toFun x :=
    g (x 0) (x 2) * r (x 1) (x 3) + g (x 1) (x 3) * r (x 0) (x 2) -
    g (x 0) (x 3) * r (x 1) (x 2) - g (x 1) (x 2) * r (x 0) (x 3) -
    s / 2 * (g (x 0) (x 2) * g (x 1) (x 3) - g (x 0) (x 3) * g (x 1) (x 2))
  map_update_add' := by
    intro de x i u v
    have he := Subsingleton.elim de (instDecidableEqFin 4)
    subst de
    fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' := by
    intro de x i a u
    have he := Subsingleton.elim de (instDecidableEqFin 4)
    subst de
    fin_cases i <;> simp [Function.update] <;> ring

theorem of_frame (b : Basis Spatial ℝ V) {g r : LinearMap.BilinForm ℝ V} {s : ℝ}
    (R : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (hb : Observer.OrthoFrame g b)
    (hs : PairSymm (fun i j k l => R ![b i,b j,b k,b l]))
    (hr : ∀ v w, r v w = ∑ i, R ![b i,v,b i,w])
    (ht : s = ∑ i, r (b i) (b i)) :
    R = expression g r s := by
  let A : FourArray Spatial := fun i j k l => R ![b i,b j,b k,b l]
  have he : A = spatialModel (spatialRicci A) := (three_dimensional hs).2
  have hc (i j) : spatialRicci A i j = r (b i) (b j) := (hr _ _).symm
  have hd : (spatialRicci A).trace = s := by
    change (∑ i, spatialRicci A i i) = _
    simp only [hc, ht]
  refine Basis.ext_multilinear (fun _ : Fin 4 => b) ?_
  intro a
  have hv : (fun i => b (a i)) = ![b (a 0), b (a 1), b (a 2), b (a 3)] := by
    funext i
    fin_cases i <;> rfl
  calc
    _ = A (a 0) (a 1) (a 2) (a 3) := congrArg R hv
    _ = spatialModel (spatialRicci A) (a 0) (a 1) (a 2) (a 3) :=
      congrArg (fun M => M (a 0) (a 1) (a 2) (a 3)) he
    _ = _ := by
      have hδ (i j) : g (b i) (b j) = delta i j := hb _ _
      simp only [spatialModel, hc, hd, expression, MultilinearMap.coe_mk, hδ]

end ThreeCurvature

namespace IsRiemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    (hg : IsRiemannian I g) (hd : finrank ℝ E = 3) {p : M}

local notation "V" => TangentSpace I p

theorem frame_three (p : M) (hg : IsRiemannian I g) (hd : finrank ℝ E = 3) :
    ∃ b : Basis Spatial ℝ (TangentSpace I p), Observer.OrthoFrame (g p).toBilinForm b := by
  letI := tangent_finite I p
  exact exists_ortho_frame (B := (g p).toBilinForm) (hg.symm p) (hg.positive p)
    ((tangent_finrank (I := I) p).trans hd)

include hd in
theorem three_curvature (x y z w : V) :
    hg.four p x y z w =
      g p x z * hg.ricciValue p y w + g p y w * hg.ricciValue p x z -
      g p x w * hg.ricciValue p y z - g p y z * hg.ricciValue p x w -
      hg.scalar p / 2 * (g p x z * g p y w - g p x w * g p y z) := by
  obtain ⟨b,hb⟩ := hg.frame_three p hd
  obtain ⟨hr,ht⟩ := hg.signed_traces (ε := fun _ => 1) (b := b) (by simp) hb
  simp only [one_mul] at hr ht
  let L := chartD I p p
  let r := (Chart.ricci (hg.representative p) (extChartAt I p p)).toBilinForm.comp
    L.toLinearMap L.toLinearMap
  have he (v u : V) : r v u = hg.ricciValue p v u := rfl
  have h : (hg.jet 0 p).toMultilinearMap =
      ThreeCurvature.expression (g p).toBilinForm r (hg.scalar p) := by
    refine ThreeCurvature.of_frame b _ hb ?_ (fun u v => (he u v).trans (hr _ _)) ht
    exact ⟨⟨fun _ _ _ _ => hg.four_swap_first _ _ _ _,
      fun _ _ _ _ => hg.four_swap_last _ _ _ _⟩, fun _ _ _ _ => hg.pair_symmetry _ _ _ _⟩
  exact DFunLike.congr_fun h ![x,y,z,w]

include hd in
theorem scalar_zero_of_ricci_zero (h : hg.ricciJet 0 p = 0) : hg.scalar p = 0 := by
  obtain ⟨b,hb⟩ := hg.frame_three p hd
  obtain ⟨_,ht⟩ := hg.signed_traces (ε := fun _ => 1) (b := b) (by simp) hb
  simp [ht, SmoothMetric.ricciValue, h]

include hd in
theorem curvature_zero_of_ricci_zero (h : hg.ricciJet 0 p = 0) : hg.jet 0 p = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have he := hg.three_curvature hd (v 0) (v 1) (v 2) (v 3)
  have hv : ![v 0,v 1,v 2,v 3] = v := by funext i; fin_cases i <;> rfl
  simpa only [SmoothMetric.four, hv, SmoothMetric.ricciValue, h, hg.scalar_zero_of_ricci_zero hd h,
    zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero] using he

include hd in
theorem three_flat_on {U : Set M} (h : hg.VacuumOn U) : ∀ p ∈ U, hg.jet 0 p = 0 :=
  fun p hp => hg.curvature_zero_of_ricci_zero hd (h p hp)

end IsRiemannian
end Curvature
