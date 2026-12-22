import Curvature.Optical.CutRows.Splitting

/-!
# Four tangent slots of the ambient curvature

Gauss row of `st:closure-frame:cut`. The two differentiated scalar
pairings agree on the affine chart of the cut. In the remaining pairings
of Christoffel symbols only the complementary projection contributes
to the difference of the two curvatures.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Chart CutAmbient CutLevel Atlas

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

attribute [local instance] CutLevel.finite

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s} (R : C.Realization t A Q L)

local notation "z₀" => atCut t A p
local notation "y₀" => C.cutChart v A p p
local notation "G" => C.cutMetric v A p

private theorem connection_entry (u w r : C.tangent p) (y : Plane)
    (hy : C.insert t v y ∈ Q.W) :
    Q.g (C.insert t v y) (christoffel Q.g (C.insert t v y) (R.push u) (R.push w)) (R.push r) =
      G y (christoffel G y (R.frame u) (R.frame w)) (R.frame r) := by
  rw [R.patch.christoffel_pair p hy,R.vertical_eq,R.vertical_eq,R.vertical_eq]
  rfl

theorem derivative_connection (x u w r : C.tangent p) :
    fderiv ℝ (fun z => Q.g z (christoffel Q.g z (R.push u) (R.push w)) (R.push r)) z₀
      (R.push x) =
    fderiv ℝ (fun y => G y (christoffel G y (R.frame u) (R.frame w)) (R.frame r)) y₀
      (R.frame x) := by
  letI := FiniteDimensional.complete ℝ E
  let H := fun z => Q.g z (christoffel Q.g z (R.push u) (R.push w)) (R.push r)
  have he : H ∘ C.insert t v =ᶠ[𝓝 y₀]
      fun y => G y (christoffel G y (R.frame u) (R.frame w)) (R.frame r) := by
    filter_upwards [(C.insert_smooth t v).continuous.continuousAt.preimage_mem_nhds
      (Q.isOpen.mem_nhds R.center_mem)] with y hy using connection_entry R u w r y hy
  have hh : ContDiffOn ℝ ∞ H Q.W :=
    (Q.block.ambient.smooth.clm_apply ((Q.block.ambient.smooth_christoffel.clm_apply
      contDiffOn_const).clm_apply contDiffOn_const)).clm_apply contDiffOn_const
  have hd := (hh.contDiffAt (Q.isOpen.mem_nhds R.center_mem)).differentiableAt (by simp)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [(hd.hasFDerivAt.comp _ (C.has_insert t v _)).fderiv,R.center] at h
  have h' := DFunLike.congr_fun h (R.frame x)
  rw [ContinuousLinearMap.comp_apply,R.vertical_eq] at h'
  exact h'

namespace Model

variable [FiniteDimensional ℝ V] {R} {F : Tensor V 0 4} {f : Fields C v}
    (m : Model R F f)
include m

theorem pair_connection (x y w r : C.tangent p) :
    Q.g z₀ (christoffel Q.g z₀ (R.push x) (R.push y))
      (christoffel Q.g z₀ (R.push w) (R.push r)) =
      G y₀ (christoffel G y₀ (R.frame x) (R.frame y))
        (christoffel G y₀ (R.frame w) (R.frame r)) -
      bilinear (f.χBar p) x y / 2 * bilinear (f.χ p) w r -
      bilinear (f.χ p) x y / 2 * bilinear (f.χBar p) w r := by
  have hp := R.patch.in_target p R.center_mem
  have hπ : R.π (christoffel Q.g z₀ (R.push x) (R.push y)) =
      C.vertical (christoffel G y₀ (R.frame x) (R.frame y)) := by
    have H := R.projected_christoffel (R.frame x) (R.frame y)
    rw [R.vertical_eq,R.vertical_eq] at H
    exact H
  have hΓ := R.patch.christoffel_pair p R.center_mem (R.frame w) (R.frame r)
    (christoffel G y₀ (R.frame x) (R.frame y))
  rw [R.center,R.vertical_eq,R.vertical_eq,(C.cutMetric_regular v A p).symm _ hp,
    Q.block.ambient.symm _ (mem_box R)] at hΓ
  rw [m.pair_split]
  rw [hπ,m.normal_B,m.normal_L,m.normal_L,m.normal_B]
  change Q.g _ _ (christoffel Q.g _ (R.linear _) (R.linear _)) - _ - _ = _
  rw [← hΓ]
  ring

theorem gauss_equation (x y w r : C.tangent p) :
    Bel.value F (L.e x).val (L.e y).val (L.e w).val (L.e r).val =
      curvatureValue G y₀ (R.frame x) (R.frame y) (R.frame w) (R.frame r) +
      (bilinear (f.χBar p) y r * bilinear (f.χ p) x w +
        bilinear (f.χ p) y r * bilinear (f.χBar p) x w -
        bilinear (f.χBar p) x r * bilinear (f.χ p) y w -
        bilinear (f.χ p) x r * bilinear (f.χBar p) y w) / 2 := by
  letI := FiniteDimensional.complete ℝ E
  rw [m.curvature]
  change curvatureValue Q.g z₀ (R.push x) (R.push y) (R.push w) (R.push r) = _
  rw [four_const Q.block.ambient (mem_box R),
    four_const (C.cutMetric_regular v A p) (R.patch.in_target p R.center_mem),
    derivative_connection R,derivative_connection R,m.pair_connection,m.pair_connection]
  ring

theorem gauss {e : Basis (Fin 2) ℝ (C.tangent p)} {o : Orientation ℝ V Slot}
    (he : L.PositiveFrame o e) (hw : Bel.IsWeyl s.flat F) :
    -(L.signed o F).rho = C.K p e +
      (C.trace f.χ p * C.trace f.χBar p - C.pairing f.χ f.χBar p) / 2 := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  have hk : C.K p e = curvatureValue G y₀
      (R.frame (e 0)) (R.frame (e 1)) (R.frame (e 0)) (R.frame (e 1)) :=
    (C.riemannian v).four_inChart (C.cutAtlas v A p) R.source _ _ _ _
  have hs := (L.slots he hw).spatial
  change Bel.value F (L.e (e 0)).val (L.e (e 1)).val (L.e (e 0)).val (L.e (e 1)).val =
    -(L.signed o F).rho at hs
  rw [← hs,m.gauss_equation,hk,C.trace_eq he.1,C.trace_eq he.1,C.pairing_eq he.1]
  simp only [Fin.sum_univ_two,m.χ_symm (e 1) (e 0),m.χBar_symm (e 1) (e 0)]
  ring

end Model
end Curvature.Optical.CutRows
