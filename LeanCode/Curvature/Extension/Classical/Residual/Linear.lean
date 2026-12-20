import Curvature.Extension.Classical.Coupled
import Curvature.Hilbert.BilinearInverse

/-!
# The linear part of the Cartesian constraints

The actual bounded map from the correction space to the source space
is assembled from entry projections and the first and second weak
derivative operators. Its representatives agree with both raw constraint
operators in Definitions 42.2 and 25.2.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Weighted

theorem on_volume {E : Type*} {f g : X → E} (h : f =ᵐ[vol ⊤] g) : f =ᵐ[volume] g := by
  rwa [vol_top] at h

theorem on_top {E : Type*} {f g : X → E} (h : f =ᵐ[volume] g) : f =ᵐ[vol ⊤] g := by
  rwa [vol_top]


section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}

theorem repr_sub (u v : Space L E ν) :
    (u - v).repr =ᵐ[volume] u.repr - v.repr := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  filter_upwards [on_volume (Space.repr_add u ((-1:ℝ) • v)),
    on_volume (Space.repr_smul (-1) v)] with x hx hx'
  rw [hx, Pi.add_apply, hx', Pi.smul_apply, neg_one_smul, Pi.sub_apply, sub_eq_add_neg]

theorem repr_sum {κ : Type*} [Fintype κ] (u : κ → Space L E ν)
    (f : κ → X → E) (h : ∀ i, (u i).repr =ᵐ[volume] f i) :
    (∑ i, u i).repr =ᵐ[volume] fun x => ∑ i, f i x := by
  classical
  suffices hi : ∀ t : Finset κ, (∑ i ∈ t, u i).repr =ᵐ[volume] fun x => ∑ i ∈ t, f i x from hi _
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [← vol_top]; exact Space.repr_zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have he := Space.repr_add (u a) (∑ i ∈ t, u i)
    exact (on_volume he).trans ((h a).add ih)

theorem repr_zero (L : Layout s ι) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) :
    (0 : Space L E ν).repr =ᵐ[volume] 0 := by rw [← vol_top]; exact Space.repr_zero

end

def pairL {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E →L[ℝ] F) (g : E →L[ℝ] G) : E →L[ℝ] Pair F G :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.toContinuousLinearMap.comp (f.prod g)

def injectZ (j : Spatial) : Z ℝ →L[ℝ] Z X :=
  mapField (orderedLayout 0) (-5/2)
    (ContinuousLinearMap.toSpanSingleton ℝ (Sobolev.axis j))

def assembleZ (v : Spatial → Z ℝ) : Z X := ∑ j, injectZ j (v j)

theorem assembleZ_repr (v : Spatial → Z ℝ) (g : Spatial → X → ℝ)
    (h : ∀ j, (v j).repr =ᵐ[volume] g j) :
    (assembleZ v).repr =ᵐ[volume] fun x => WithLp.toLp 2 (fun j => g j x) := by
  have he (j : Spatial) : (injectZ j (v j)).repr =ᵐ[volume]
      (fun x => g j x • Sobolev.axis j) := by
    have hu := mapField_repr
      (ContinuousLinearMap.toSpanSingleton ℝ (Sobolev.axis j)) (v j)
    filter_upwards [on_volume hu, h j] with x hx hx'
    rw [injectZ, hx, hx']
    rfl
  refine (repr_sum _ _ he).trans (.of_forall fun x => ?_)
  exact Sobolev.sum_coord_axis (WithLp.toLp 2 (fun j => g j x))

def scalarLinear : A Sym →L[ℝ] Z ℝ :=
  ∑ i, ∑ j, (weakEntryA (entry i j) i j - weakEntryA (entry j j) i i)

def vectorLinear (j : Spatial) : T Sym →L[ℝ] Z ℝ :=
  ∑ i, weakEntryT (entry i j) i

def momentumLinear : T Sym →L[ℝ] Z X := ∑ j, (injectZ j).comp (vectorLinear j)

theorem scalarLinear_repr (u : A Sym) :
    (scalarLinear u).repr =ᵐ[volume] Radial.L ⊤ (matrixField u.repr) := by
  simp only [scalarLinear, sum_apply, sub_apply]
  unfold Radial.L
  refine repr_sum _ (fun i x => ∑ j, _) (fun i => ?_)
  refine repr_sum _ (fun j x => _) (fun j => ?_)
  have ha := weakEntryA_repr (entry i j) i j u
  have hb := weakEntryA_repr (entry j j) i i u
  exact (repr_sub _ _).trans ((on_volume ha).sub (on_volume hb))

theorem vectorLinear_repr (j : Spatial) (u : T Sym) :
    (vectorLinear j u).repr =ᵐ[volume] fun x => Radial.D ⊤ (matrixField u.repr) x j := by
  simp only [vectorLinear, sum_apply, Radial.D_apply]
  refine repr_sum _ (fun i x => _) (fun i => ?_)
  rw [← vol_top]
  exact weakEntryT_repr (entry i j) i u

theorem momentumLinear_apply (u : T Sym) :
    momentumLinear u = assembleZ (fun j => vectorLinear j u) := by
  simp only [momentumLinear, sum_apply, ContinuousLinearMap.comp_apply, assembleZ]

theorem momentumLinear_repr (u : T Sym) :
    (momentumLinear u).repr =ᵐ[volume] Radial.D ⊤ (matrixField u.repr) := by
  rw [momentumLinear_apply]
  exact assembleZ_repr _ _ (fun j => vectorLinear_repr j u)

/-- The linearized constraint on the correction Hilbert space. -/
def L0 : Correction →L[ℝ] Y :=
  let p₁ : P →L[ℝ] A Sym := WithLp.fstL 2 ℝ (A Sym) (T Sym)
  let p₂ : P →L[ℝ] T Sym := WithLp.sndL 2 ℝ (A Sym) (T Sym)
  pairL (E := Correction) (F := Z ℝ) (G := Z X)
    (scalarLinear.comp (p₁.comp correctionSpace.subtypeL))
    (momentumLinear.comp (p₂.comp correctionSpace.subtypeL))

theorem L0_apply (z : Correction) :
    L0 z = WithLp.toLp 2 (scalarLinear z.val.fst, momentumLinear z.val.snd) := rfl

theorem L0_repr (z : Correction) : RepresentsY (L0 z) (L0Raw z) :=
  ⟨scalarLinear_repr z.val.fst, momentumLinear_repr z.val.snd⟩

end Curvature.Extension.Classical.Residual
