import Curvature.Initial.ForcedStrip.FirstNormal.Half.Plans
import Curvature.Initial.ForcedStrip.VectorTrace.Time.Horizontal
import Curvature.Initial.ForcedStrip.VectorTrace.Regular

/-!
# Multiplication by real vectors on a leaf

For `st:initial-angular:W-bounds` use the real coordinate arrays
inside the complex Sobolev row. The real and imaginary derivative
columns reduce to the vector covariant derivative and zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Half
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame length times)
open Low (vectorSize)
open Norms (leafH leafLp stripLp componentsH components magnitude mixedH mixedComponents
  mixedLp timeLp timeMeasure timeSup multiplier stripSup)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (scalar scalarSlot vector vectorIndex p reciprocal)
open Phase (coordinate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s : ℝ} {x : Ambient} {V Z : Ambient → Ambient} {f : Ambient → ℝ}
    (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
    (hs : s ∈ times 2)

def sizeV (F : Phase) (w : Sphere) (s : ℝ) (V : Ambient → Ambient) :=
  componentsH F w s (1/2) (coordinate V)

def multV (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient) :=
  multiplier F g w (vectorSize g V) (F.vectorPLength g w V)

theorem scalar_row (F : Phase) (w : Sphere) (s : ℝ) (f : Ambient → ℝ) :
    componentsH F w s (1/2) (components (scalar ∘ f)) = leafH F w s (1/2) f := by
  rw [componentsH,Fintype.sum_subsingleton _ scalarSlot]
  rfl

theorem vector_row (F : Phase) (w : Sphere) (s : ℝ) (V : Ambient → Ambient) :
    componentsH F w s (1/2) (components (vector ∘ V)) = sizeV F w s V :=
  vectorIndex.sum_comp (fun j => leafH F w s (1/2) (coordinate V j))

theorem smooth_components {r t : ℕ} {u : Ambient → AmbientTensor r t}
    (hu : Regular (F.S w) u) (s : ℝ) :
    Leaf.SmoothRow F w s (Leaf.ofReal (components u)) :=
  fun i => Leaf.smooth_of_regular
    ((hu.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post Complex.ofRealCLM.contDiff) s

theorem leaf_sup (hs : s ∈ times 2) (f : Ambient → ℝ) :
    leafLp F g w s ⊤ f ≤ stripSup F w f := by
  rw [leafLp,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => ?_)
  exact le_iSup₂_of_le _ (F.mem w (z := (s,y)) ⟨hs,trivial⟩) le_rfl

include H hs

theorem vector_coefficient (hV : Regular (F.S w) V) :
    Leaf.coefficient g F w s (Leaf.ofReal (components (vector ∘ V))) ≤ multV F g w V := by
  have hp := H.ambient.data.positive
  have hz : Regular (F.S w) (fun _ => (0:Ambient)) :=
    fun _ _ => ⟨univ,fun _ => 0,isOpen_univ,trivial,contDiffOn_const,fun _ _ => rfl⟩
  have h₀ (x) (hx : x ∈ F.S w) : F.tensorPLength g w (vector ∘ (fun _ => (0:Ambient))) x = 0 := by
    simp only [Phase.tensorPLength,LapseMultipliers.vector_deriv hz hx,
      Phase.vectorD,fderivWithin_const_apply,zero_apply,
      map_zero,add_zero]
    simp [Norms.length,Norms.change]
  have he : Norms.magnitude g (vector ∘ V) = vectorSize g V :=
    funext fun x => LapseMultipliers.vector_length (hp x) _
  change Leaf.lpRow F g w s ⊤ (Leaf.ofReal (components (vector ∘ V))) +
    leafLp F g w s 2 (fun x => Leaf.combined (F.tensorPLength g w (vector ∘ V) x)
      (F.tensorPLength g w (vector ∘ (fun _ => (0:Ambient))) x)) ≤ _
  rw [Leaf.lpRow_ofReal,he]
  refine add_le_add (leaf_sup hs _) (le_trans ?_ (le_iSup₂_of_le s hs le_rfl))
  refine le_of_eq (eLpNorm_congr_ae (.of_forall fun y => ?_))
  have hx := F.mem w (z := (s,y)) ⟨hs,trivial⟩
  simp only [Phase.pullScalar,Leaf.combined,h₀ _ hx,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,Real.sqrt_sq (show 0 ≤ F.tensorPLength g w (vector ∘ V) _ from Real.sqrt_nonneg _)]
  simp only [Phase.tensorPLength,LapseMultipliers.vector_deriv hV hx,
    LapseMultipliers.vector_length (hp _),Phase.vectorPLength]

theorem vector_multiplier {r t l n : ℕ} (ht : (r,t) ∈ T.members) (hn : (l,n) ∈ T.members)
    (D : Leaf.Layout.Plan 1 0 r t l n) (hV : Regular (F.S w) V)
    (hc : multV F g w V < ⊤) {u : Ambient → AmbientTensor r t} (hu : Regular (F.S w) u)
    (hfin : componentsH F w s (1/2) (components u) < ⊤) (z : Ambient → AmbientTensor l n)
    (he : ∀ x ∈ F.S w, ∀ i, D.product (g x) (fun j => (vector (V x) j : ℂ))
      (fun j => (u x j : ℂ)) i = (z x i : ℂ)) :
    componentsH F w s (1/2) (components z) ≤ ENNReal.ofReal CL * multV F g w V *
      componentsH F w s (1/2) (components u) := by
  have hv := vector_coefficient H hs hV
  obtain ⟨A⟩ := H.calculus.leaf.coefficient w s hs T.vector ht hn D (1/2) (by norm_num) _
    (smooth_components (hV.post vector.contDiff) s) (hv.trans_lt hc)
  obtain ⟨Z,hZ⟩ := Leaf.finite_iff.mp hfin
  let f := fun j y => (u (F.X w (s,y)) j : ℂ)
  have hz : Leaf.Charts f Z := by
    refine ⟨fun i => ?_,hZ⟩
    exact ((hu.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post
      Complex.ofRealCLM.contDiff).smooth.comp_contDiff (F.chart w hs).1 (fun _ =>
        F.mem w ⟨hs,trivial⟩)
  refine le_trans ?_ ((A.smooth_estimate hz).trans (mul_le_mul_left (mul_le_mul_right hv _) _))
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => congrArg (Norms.size (1/2)) ?_
  exact funext fun y => (he _ (F.mem w ⟨hs,trivial⟩) i).symm

theorem vector_smul (hV : Regular (F.S w) V) (hc : multV F g w V < ⊤)
    (hf : Regular (F.S w) f) (ht : leafH F w s (1/2) f < ⊤) :
    sizeV F w s (f • V) ≤ ENNReal.ofReal CL * multV F g w V * leafH F w s (1/2) f := by
  rw [← vector_row,← scalar_row]
  refine vector_multiplier H hs T.scalar T.vector smulPlan hV hc (hf.post scalar.contDiff)
    (show _ < ⊤ from (scalar_row F w s f).trans_lt ht) _ ?_
  exact fun x _ i => smul_plan _ _ _ i

theorem vector_inner (hV : Regular (F.S w) V) (hc : multV F g w V < ⊤)
    (hZ : Regular (F.S w) Z) (ht : sizeV F w s Z < ⊤) :
    leafH F w s (1/2) (fun x => form (g x) (V x) (Z x)) ≤
      ENNReal.ofReal CL * multV F g w V * sizeV F w s Z := by
  rw [← scalar_row,← vector_row]
  refine vector_multiplier H hs T.vector T.scalar innerPlan hV hc (hZ.post vector.contDiff)
    (show _ < ⊤ from (vector_row F w s Z).trans_lt ht) _ ?_
  exact fun x _ i => inner_plan _ _ _ i

theorem vector_shape (hV : Regular (F.S w) V) (hc : multV F g w V < ⊤)
    (ht : componentsH F w s (1/2) (components (F.thetaArray g w)) < ⊤) :
    sizeV F w s (fun x => F.shape g w x (V x)) ≤ ENNReal.ofReal CL * multV F g w V *
      componentsH F w s (1/2) (components (F.thetaArray g w)) := by
  rw [← vector_row]
  exact vector_multiplier H hs T.covariant T.vector shapePlan hV hc
    ((H.inverse.joint_thetaArray H.ambient).restrict w) ht _
      (fun x _ i => shape_plan F g w x (V x) H.ambient.data.positive i)

end Curvature.Initial.ForcedStrip.FirstNormal.Half
