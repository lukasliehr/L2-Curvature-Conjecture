import Curvature.Graph.FirstJets.Smooth
import Curvature.Graph.FirstJets.Quadratic

/-!
# A common compact set of admissible first jets

Impose the uniform inverse bound on the spatial map through
a closed family of inequalities. On the compact wave coefficient
set the Gram matrix depends continuously on the variables. Only
after imposing its positive lower bound do we use the projection.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)

open Matrix

def spatialSet (C : ℝ) : Set (X →L[ℝ] X) :=
  closedBall 0 C ∩ {L | ∀ v, ‖v‖ ≤ C * ‖L v‖}

theorem spatial_compact (C : ℝ) : IsCompact (spatialSet C) := by
  apply (isCompact_closedBall _ _).inter_right
  rw [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem spatial_invertible {C : ℝ} {D : X →L[ℝ] X} (hd : D ∈ spatialSet C) :
    D.IsInvertible := by
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have hh := hd.2 v
    rw [hv,norm_zero,mul_zero] at hh
    exact norm_le_zero_iff.mp hh
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rfl).mp hi
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

def closedBase (C a : ℝ) : Set Jet :=
  Einstein.canonicalSet C ×ˢ spatialSet C ×ˢ closedBall 0 (slope C a)

def positiveSet (C a : ℝ) : Set Jet :=
  {c | c ∈ closedBase C a ∧
    ∀ v : X, (gramBound C a)⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ gram c *ᵥ v.ofLp}

def compactSet (C a : ℝ) : Set Jet :=
  {c | c ∈ positiveSet C a ∧ C⁻¹ ^ 2 ≤ denom c}

theorem gram_pos {c : Jet} {d : ℝ} (hd : 0 < d)
    (hl : ∀ v : X, d * ‖v‖^2 ≤ v.ofLp ⬝ᵥ gram c *ᵥ v.ofLp) :
    (gram c).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (gram_symm c))
  intro v hv
  let w : X := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
  rw [star_trivial]
  exact (mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le (hl w)

theorem closedBase_compact (C a : ℝ) : IsCompact (closedBase C a) :=
  (Einstein.canonicalSet_compact C).prod ((spatial_compact C).prod (isCompact_closedBall _ _))

theorem closedBase_physical {C : ℝ} (hC : 1 ≤ C) (a : ℝ) : closedBase C a ⊆ physical :=
  fun _ hc => Einstein.canonicalSet_admissible (zero_lt_one.trans_le hC) hc.1

theorem positiveSet_nonsingular {C : ℝ} (hC : 1 ≤ C) (a : ℝ) :
    positiveSet C a ⊆ nonsingular :=
  fun _ hc => ⟨closedBase_physical hC a hc.1,
    (gram_pos (inv_pos.mpr (gramBound_pos hC a)) hc.2).det_pos.ne'⟩

theorem compactSet_good {C : ℝ} (hC : 1 ≤ C) (a : ℝ) :
    compactSet C a ⊆ good :=
  fun _ hc => ⟨⟨positiveSet_nonsingular hC a hc.1,
    (sq_pos_of_pos (inv_pos.mpr (zero_lt_one.trans_le hC))).trans_le hc.2⟩,
    spatial_invertible hc.1.1.2.1⟩

private theorem compact_restrict {K : Set Jet} (hK : IsCompact K)
    {p : Jet → Prop} (hp : IsClosed {c : K | p c.val}) :
    IsCompact {c | c ∈ K ∧ p c} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : {c | c ∈ K ∧ p c} = Subtype.val '' {c : K | p c.val} := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨c,hc,rfl⟩; exact ⟨c.property,hc⟩⟩
  rw [he]
  exact hp.isCompact.image continuous_subtype_val

theorem positiveSet_compact {C : ℝ} (hC : 1 ≤ C) (a : ℝ) : IsCompact (positiveSet C a) := by
  apply compact_restrict (closedBase_compact C a)
  have hg := (gram_physical.continuousOn.mono (closedBase_physical hC a)).restrict
  rw [setOf_forall]
  exact isClosed_iInter fun v => isClosed_le continuous_const
    (continuous_const.dotProduct (hg.matrix_mulVec continuous_const))

theorem isCompact_compactSet {C : ℝ} (hC : 1 ≤ C) (a : ℝ) : IsCompact (compactSet C a) := by
  apply compact_restrict (positiveSet_compact hC a)
  exact isClosed_le continuous_const
    ((denom_nonsingular.continuousOn.mono (positiveSet_nonsingular hC a)).restrict)

theorem uniform_derivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Jet → F} (hf : ContDiffOn ℝ ∞ f good) {C : ℝ} (hC : 1 ≤ C) (a : ℝ) (m : ℕ) :
    ∃ B : ℝ, ∀ c ∈ compactSet C a, ‖iteratedFDeriv ℝ m f c‖ ≤ B :=
  (isCompact_compactSet hC a).exists_bound_of_continuousOn (f := iteratedFDeriv ℝ m f)
    (fun _ hx => ((hf.contDiffAt (good_open.mem_nhds (compactSet_good hC a hx))).continuousAt_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).continuousWithinAt)

end Curvature.Graph.FirstJets
