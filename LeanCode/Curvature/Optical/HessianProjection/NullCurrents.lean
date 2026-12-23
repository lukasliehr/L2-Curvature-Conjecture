import Curvature.Optical.HessianProjection.Setting

/-!
# The null currents of an ordered pair

For `st:angular:products`, `st:x3-143:first-current` and `st:fm143-2:null-currents`. An ordered pair
of angles with the radii `λ, λ'` has the coefficients `c₊ = ia/(λ'q)` and `C = 1/(λλ'q²)`. For two
complex scalars `F, G` on the slab the null currents are `J₁ = -c₊FG L` and `J₂ = -C F U(G) L'`,
with the fluxes `-c₊FG` and `-C F U(G)` through the slices. A complexified field is the pair of its
real and its imaginary part. All differentials are one-sided at the time faces of the slab.

A spatial vector field `Y` has the bulk divergence `n⁻¹ div (nY) = div Y + Y(log n)`, which belongs
to the volume `n dt dμ_t`. The divergence of the slice belongs to `dμ_t` alone.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)

variable {J : Time.Domain} {E M V A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace A] [ChartedSpace V A]
    {D : NormalSlab J E M} {O : Set A}

local notation "𝓢" => 𝓘(ℝ,E)

/-! ### The currents -/

section Currents

variable (P : PositivePhase D V O) (p : ℝ × M) (θ θ' : A) (l l' : ℝ) (f g : ℝ × M → ℂ)

/-- The coefficient `c₊ = ia/(λ'q)`. -/
def cPlus : ℂ := Complex.I * (a P p θ : ℂ) / ((l' * q P p θ θ' : ℝ) : ℂ)

/-- The coefficient `C = 1/(λλ'q²)`. -/
def cPair : ℝ := 1 / (l * l' * q P p θ θ' ^ 2)

/-- The derivative `U(G)` along the spatial vector `U = N - sN'`. -/
def pairD : ℂ := diff J g p ((0:ℝ),U P p θ θ')

/-- The density `R₁ = c₊FG`. -/
def flux₁ : ℂ := cPlus P p θ θ' l' * (f p * g p)

/-- The density `R₂ = C F U(G)`. -/
def flux₂ : ℂ := (cPair P p θ θ' l l' : ℂ) * (f p * pairD P p θ θ' g)

/-- The complexified vector `zY`, as the pair of its real and its imaginary part. -/
def complexVector (z : ℂ) (Y : ℝ × E) : (ℝ × E) × (ℝ × E) := (z.re • Y,z.im • Y)

/-- The first current `J₁ = -c₊FG L`, with `L` of the first angle. -/
def current₁ : (ℝ × E) × (ℝ × E) := complexVector (-flux₁ P p θ θ' l' f g) (P.L p θ)

/-- The second current `J₂ = -C F U(G) L'`, with `L'` of the second angle. -/
def current₂ : (ℝ × E) × (ℝ × E) := complexVector (-flux₂ P p θ θ' l l' f g) (P.L p θ')

/-- The pairing `n dt(J)` of a complexified vector with the clock, the flux density through the
slices for the measure `dμ_t`. -/
def clockFlux (D : NormalSlab J E M) (p : ℝ × M) (Y : (ℝ × E) × (ℝ × E)) : ℂ :=
  Coarea.complexPart (D.n p * Y.1.1) (D.n p * Y.2.1)

variable {p}

/-- Since `n dt(L) = 1`, the flux density of `zL` is `z`. -/
theorem clockFlux_null (hp : p.1 ∈ J.carrier) (z : ℂ) :
    clockFlux D p (complexVector z (P.L p θ)) = z := by
  have hn : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  have h : (P.L p θ).1 = (D.n p)⁻¹ := add_zero _
  have h₁ (r : ℝ) : D.n p * (r • P.L p θ).1 = r := by
    rw [Prod.smul_fst,h,smul_eq_mul,mul_left_comm,mul_inv_cancel₀ hn,mul_one]
  change Coarea.complexPart (D.n p * (z.re • P.L p θ).1) (D.n p * (z.im • P.L p θ).1) = z
  rw [h₁,h₁,Coarea.complexPart]
  exact Complex.re_add_im z

/-- `n dt(J₁) = -c₊FG` and `n dt(J₂) = -C F U(G)`, also on the two time faces. -/
theorem clockFlux_currents (hp : p.1 ∈ J.carrier) :
    clockFlux D p (current₁ P p θ θ' l' f g) = -flux₁ P p θ θ' l' f g ∧
      clockFlux D p (current₂ P p θ θ' l l' f g) = -flux₂ P p θ θ' l l' f g :=
  ⟨clockFlux_null P θ hp _,clockFlux_null P θ' hp _⟩

end Currents

/-! ### The divergences of a spatial vector field -/

section Divergence

variable [IsManifold 𝓘(ℝ,E) ∞ M] {X : ℝ × M → E} {p : ℝ × M}

private theorem log_lapse (hp : p.1 ∈ J.carrier) (Y : ℝ × E) :
    D.n p * diff J (fun q => Real.log (D.n q)) p Y = diff J D.n p Y := by
  have hn : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  have h₁ := differentiable_preferred (E := E) (p := p) (f := D.n) D.smooth_lapse hp
  have h₂ : coord (preferred (E := E) p) D.n (coords (preferred (E := E) p) p) = D.n p :=
    congrArg D.n (Prod.ext rfl ((preferred p).left_inv (preferred_source p)))
  have h₃ := (h₁.hasFDerivWithinAt.log (h₂.trans_ne hn)).fderivWithin
    (side_unique J E _ ⟨hp,mem_univ _⟩)
  have h₄ : diff J (fun q => Real.log (D.n q)) p Y =
      ((coord (preferred (E := E) p) D.n (coords (preferred (E := E) p) p))⁻¹ • diff J D.n p) Y :=
    DFunLike.congr_fun h₃ Y
  rw [h₄,h₂,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hn]

/-- In the bulk a spatial vector field has the divergence `n⁻¹ div (nX) = div X + X(log n)`, where
`div` is the divergence of the slices. -/
theorem bulk_divergence (hp : p.1 ∈ J.carrier) (hX : SliceDiff X p) :
    (D.n p)⁻¹ * sliceDiv D (fun q => D.n q • X q) p = div4 D X p ∧
      div4 D X p = sliceDiv D X p + diff J (fun q => Real.log (D.n q)) p ((0:ℝ),X p) := by
  have hn : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  have hs : SmoothFunction J E D.n := D.smooth_lapse
  have hd : MDifferentiableAt 𝓢 𝓘(ℝ,ℝ) (fun x => D.n (p.1,x)) p.2 :=
    ((D.smooth_n.in_space hp) p.2).mdifferentiableAt (by simp)
  refine ⟨?_,congrArg (sliceDiv D X p + ·) (logGrad_pair hp (X p))⟩
  have h₁ := div4_smul (D := D) hp hX hd
  have h₂ : div4 D (fun q => D.n q • X q) p =
      sliceDiv D (fun q => D.n q • X q) p + D.n p * D.slice p (logGrad D p) (X p) := by
    rw [div4,map_smul,smul_eq_mul]
  have h₃ : mvfderiv 𝓢 (fun x => D.n (p.1,x)) p.2 (X p) =
      D.n p * D.slice p (logGrad D p) (X p) := by
    rw [logGrad_pair hp,log_lapse hp]
    exact (diff_slice hs hp D (X p)).symm
  rw [h₂,h₃] at h₁
  rw [add_right_cancel h₁,inv_mul_cancel_left₀ hn]

end Divergence
end Curvature.Optical.Canonical
