import Curvature.DivCurl.Recovery.Commute.Ricci
import Curvature.ScalarRegion.ConnectionProducts.Jet

/-!
# Curvature slots after an ordered prefix of covariant derivatives

Identify the two conventions for the curvature jet and use
derivative-compatible components in a moving basis. The resulting
trace contracts slots one and three among the four curvature slots,
leaving every differentiation slot untouched.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature
open Tensor
open Harmonic (X)
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open DivCurl.Recovery.Commute
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {p : M}

namespace IsRiemannian

theorem covJets_curvature (j : ℕ) :
    hg.covJets (curvature_regular hg).coarea j = hg.jetTensor j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [covJets_succ,ih]
    have ha : HasChartExtensions I I (id : M → M) := chartExtensions_of_smooth contMDiff_id
    have hr := hg.regular_jetTensor ha Initial.basis j
    exact (Cap.derivative_eq_covariantDerivative ha hg.toSmoothMetric hr).symm.trans
      ((Cap.localDerivative_global ha hg.toSmoothMetric hr).symm.trans
        (ScalarRegion.ConnectionProducts.derivative_jet ha hg.toSmoothMetric Initial.basis j))

end IsRiemannian

namespace Hilbert.RicciTrace

def riemann (L : List Spatial) (x : Based M) : FourArray Spatial :=
  fun i j k l => jet hg (curvature_regular hg) ![i,j,k,l] L x

def ricci (L : List Spatial) (x : Based M) : Block :=
  Matrix.of fun i j => jet hg (ricci_regular hg) ![i,j] L x

theorem curvature_entry (x : Based M) (i j k l : Spatial) :
    riemann hg [] x i j k l = hg.four x.1 (x.2 i) (x.2 j) (x.2 k) (x.2 l) := by
  change components x.2 0 4 (hg.curvatureTensor x.1) (Fin.elim0,![i,j,k,l]) = _
  rw [components_eq_evaluate,hg.curvatureTensor_apply]
  rfl

theorem skew (L : List Spatial) (x : Based M) : PairSkew (riemann hg L x) := by
  constructor
  · intro i j k l
    refine (ordered_jet hg (curvature_regular hg) ![i,j,k,l]).eq
      (ordered_jet hg (curvature_regular hg) ![j,i,k,l]).neg ?_ L x
    intro y
    exact (curvature_entry hg y i j k l).trans ((hg.four_swap_first _ _ _ _).trans
      (congrArg Neg.neg (curvature_entry hg y j i k l).symm))
  · intro i j k l
    refine (ordered_jet hg (curvature_regular hg) ![i,j,k,l]).eq
      (ordered_jet hg (curvature_regular hg) ![i,j,l,k]).neg ?_ L x
    intro y
    exact (curvature_entry hg y i j k l).trans ((hg.four_swap_last _ _ _ _).trans
      (congrArg Neg.neg (curvature_entry hg y i j l k).symm))

theorem contracted (L : List Spatial) (e : Frame hg p) (j l : Spatial) :
    ricci hg L ⟨p,e.val⟩ j l = ∑ i, riemann hg L ⟨p,e.val⟩ i j i l := by
  simp only [ricci,Matrix.of_apply,riemann,ricci_trace,inv_frame,ite_mul,one_mul,zero_mul,
    Fintype.sum_ite_eq]

end Hilbert.RicciTrace
end Curvature
