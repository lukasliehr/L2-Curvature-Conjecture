import Curvature.Geometry.NormalProduct.Dependence
import Curvature.Geometry.NormalProduct.Assembly.Initial

/-!
# Transport between full leaves and the inverse label

For `st:main:normal-product`, evaluate a trajectory at a fixed time
and corestrict to that full level. Uniqueness gives smooth mutually
inverse maps between any two levels, independently of the choice of
initial labels.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t) (ht : SmoothScalar I t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)

local notation "S" => 𝓘(ℝ,X)

def evaluate (s : J) (p : M) : Leaf J t s :=
  ⟨h.trajectory ht hall p s.val,h.trajectory_level ht hall p s.property⟩

theorem evaluate_smooth (s : J) : ContMDiff I S ∞ (h.evaluate ht hall s) :=
  h.corestrict (h.trajectory_fixed ht hall s.property)

theorem evaluate_self (s : J) (p : Leaf J t s) : h.evaluate ht hall s p.val = p := by
  apply Subtype.ext
  exact (congrArg (h.trajectory ht hall p.val) p.property.symm).trans
    (h.trajectory_initial ht hall p.val)

theorem evaluate_rebase (s : J) (p : M) {r : ℝ} (hr : r ∈ J.carrier) :
    h.evaluate ht hall s (h.trajectory ht hall p r) = h.evaluate ht hall s p :=
  Subtype.ext (h.trajectory_rebase ht hall p hr s.property)

/-- The real-clock flow between full level subtypes, including caps. -/
def transport (s r : J) : Leaf J t s ≃ₘ^∞⟮S,S⟯ Leaf J t r where
  toFun := h.evaluate ht hall r ∘ Temporal.inclusion J t s
  invFun := h.evaluate ht hall s ∘ Temporal.inclusion J t r
  left_inv p := (h.evaluate_rebase ht hall s p.val r.property).trans (h.evaluate_self ht hall s p)
  right_inv p := (h.evaluate_rebase ht hall r p.val s.property).trans (h.evaluate_self ht hall r p)
  contMDiff_toFun := (h.evaluate_smooth ht hall r).comp (h.slab.smooth s)
  contMDiff_invFun := (h.evaluate_smooth ht hall s).comp (h.slab.smooth r)

theorem transport_apply (s r : J) (p : Leaf J t s) :
    (h.transport ht hall s r p).val = h.trajectory ht hall p.val r.val := rfl

variable {s : J} (d : N ≃ₘ^∞⟮S,S⟯ Leaf J t s)

def labelled (z : ℝ × N) := h.trajectory ht hall (d z.2).val z.1

def returnLabel (p : M) : N := d.symm (h.evaluate ht hall s p)

theorem labelled_start (x : N) : h.labelled ht hall d (s,x) = (d x).val :=
  congrArg Subtype.val (h.evaluate_self ht hall s (d x))

theorem return_labelled {r : ℝ} (hr : r ∈ J.carrier) (x : N) :
    h.returnLabel ht hall d (h.labelled ht hall d (r,x)) = x := by
  rw [returnLabel,labelled,h.evaluate_rebase ht hall s _ hr,h.evaluate_self,d.symm_apply_apply]

theorem labelled_return (p : M) :
    h.labelled ht hall d (t p,h.returnLabel ht hall d p) = p := by
  rw [labelled,returnLabel,d.apply_symm_apply]
  exact (h.trajectory_rebase ht hall p s.property (h.slab.values p)).trans
    (h.trajectory_initial ht hall p)

theorem returnLabel_smooth : ContMDiff I S ∞ (h.returnLabel ht hall d) :=
  d.symm.contMDiff.comp (h.evaluate_smooth ht hall s)

def productHomeomorph : J × N ≃ₜ M where
  toFun z := h.labelled ht hall d (z.1,z.2)
  invFun p := (⟨t p,h.slab.values p⟩,h.returnLabel ht hall d p)
  left_inv z := Prod.ext (Subtype.ext (h.trajectory_level ht hall (d z.2).val z.1.property))
    (h.return_labelled ht hall d z.1.property z.2)
  right_inv p := h.labelled_return ht hall d p
  continuous_toFun := (h.trajectory_continuous ht hall).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp (d.continuous.comp continuous_snd)))
  continuous_invFun := (h.slab.clock.continuous.subtype_mk _).prodMk
    (h.returnLabel_smooth ht hall d).continuous

end Curvature.Temporal.Space
