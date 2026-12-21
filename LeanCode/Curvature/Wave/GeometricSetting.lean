import Curvature.Wave.GeometricSetting.Chart

/-!
# The geometric scalar current

Definition 18.12 (`st:wave:geometric-setting`). Use `Slices` for the
spacelike hypothesis, `Multiplier` for the smooth future unit field,
and `differential`, `Q`, `deformation`, `current` for the four fields.
`CoordinateDomain.hasOrder_iff_joint` identifies the regularity of all
within-slab partials with the corresponding ambient differentiability
on the allowed side. The connection is continuous through both caps.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator Matrix ContDiff
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} (M : CoordinateMetric d)

theorem metric_smooth : ContDiffOn ℝ ∞ M.g M.domain.carrier := M.smooth.joint

theorem derivative_metric (i j k : Fin (d+1)) {p : Point d} (hp : p ∈ M.domain.carrier) :
    M.domain.derivative i (fun q => M.g q j k) p = M.domain.derivative i M.g p j k :=
  (((M.smooth 1).has hp i).coeff j k).eq hp

theorem christoffel_continuous (i j k : Fin (d+1)) :
    ContinuousOn (fun p => M.Γ p i j k) M.domain.carrier := by
  have hd (a b c : Fin (d+1)) :
      ContinuousOn (fun p => M.domain.derivative a M.g p b c) M.domain.carrier :=
    (continuous_id.matrix_elem b c).comp_continuousOn ((M.smooth 1).cont_derivative a)
  simp_rw [christoffel]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)
  exact ((continuous_id.matrix_elem j l).comp_continuousOn M.inverse_continuous).mul
    (((hd i k l).add (hd k i l)).sub (hd l i k))

theorem tensorD_continuous {r s : ℕ} {W : Point d → Tensor.Entries (Fin (d+1)) r s}
    (h : ∀ I J, M.domain.HasOrder 1 (fun p => W p I J))
    (I : Fin r → Fin (d+1)) (i : Fin (d+1)) (J : Fin s → Fin (d+1)) :
    ContinuousOn (fun p => M.tensorD W p I (Fin.cons i J)) M.domain.carrier := by
  simp_rw [tensorD_apply]
  refine (((h I J).cont_derivative i).add (continuousOn_finsetSum _ fun a _ =>
    continuousOn_finsetSum _ fun k _ => ?_)).sub (continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun k _ => ?_)
  · exact (M.christoffel_continuous i (I a) k).mul (h (Function.update I a k) J).cont
  · exact (M.christoffel_continuous i k (J a)).mul (h I (Function.update J a k)).cont

theorem vectorD_apply {X : Point d → Vec (d+1)} (h : M.domain.HasOrder 1 X)
    {p : Point d} (hp : p ∈ M.domain.carrier) (i j : Fin (d+1)) :
    M.vectorD X p i j = M.domain.derivative i (fun q => X q j) p +
      ∑ k, M.Γ p i j k * X p k := by
  rw [((h.has hp i).entry j).eq hp]
  rfl

theorem covectorD_apply {A : Point d → Vec (d+1)} (h : M.domain.HasOrder 1 A)
    {p : Point d} (hp : p ∈ M.domain.carrier) (i j : Fin (d+1)) :
    M.covectorD A p i j = M.domain.derivative i (fun q => A q j) p -
      ∑ k, M.Γ p i k j * A p k := by
  rw [((h.has hp i).entry j).eq hp]
  rfl

end Curvature.Wave.CoordinateMetric
