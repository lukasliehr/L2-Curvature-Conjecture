import Curvature.Aggregation.CapInputs.SingleCap

/-!
# The physical scalar cap pair

Definition `st:fm144-1:scalar-cap-input`. Two physical caps on one charted slab share the symbol
`f = χ₀ τ (b - 1)^p`, its label interval, the scale `Λ = 2^j`, the constant `c_*` and the annular
datum `v`. Each cap has its own weight and mass. The radial data are `v_i = (λ/Λ)^(-i) v`, and the
caps of `b^r f` are bounded with `D_k = C₀ (A c_*)^k (1+k)⁴`. The constants are parameters, chosen
before the scale, the power, the centres and the data.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (SliceFrame rank)

variable {S Kg : ℝ}

/-! ### Constants -/

/-- The larger ones of two lists of constants. -/
def SingleConstants.sup (κ κ' : SingleConstants) : SingleConstants where
  K := max κ.K κ'.K
  A := max κ.A κ'.A
  C := max κ.C κ'.C
  one_le_K := κ.one_le_K.trans (le_max_left _ _)
  K_le_A := max_le_max κ.K_le_A κ'.K_le_A
  one_le_C := κ.one_le_C.trans (le_max_left _ _)

/-- A physical cap with larger constants. Two caps with different constants are caps with the
common constants `κ.sup κ'`. -/
def PhysicalCap.enlarge {G : ChartedSlab S Kg} {F : SymbolData G} {h : AnnularDatum}
    {κ κ' : SingleConstants} (c : PhysicalCap G F h κ) (hK : κ.K ≤ κ'.K) (hA : κ.A ≤ κ'.A)
    (hC : κ.C ≤ κ'.C) : PhysicalCap G F h κ' where
  toChordCap := c.toChordCap.enlarge hK
  estimates := c.estimates.mono hK hA hC

/-- The constants of a pair of caps, fixed before the scale, the power, the centres and the data.
`single` serves both single caps, `ℓ` bounds the length of the label interval, `K` dominates the
chord constants, and `A ≥ K`, `C ≥ 1` give the weights `D_k = C (A c_*)^k (1+k)⁴`. -/
structure PairConstants where
  single : SingleConstants
  ℓ : ℝ
  K : ℝ
  A : ℝ
  C : ℝ
  single_le : single.K ≤ K
  K_le_A : K ≤ A
  one_le_C : 1 ≤ C

namespace PairConstants

variable (κ : PairConstants)

theorem one_le_K : 1 ≤ κ.K := κ.single.one_le_K.trans κ.single_le

theorem one_le_A : 1 ≤ κ.A := κ.one_le_K.trans κ.K_le_A

end PairConstants

/-! ### The pair -/

namespace SymbolData

variable {G : ChartedSlab S Kg} (F : SymbolData G)

/-- The symbol `b^r f` with complex values. -/
def weighted (r : ℤ) (q : Event) (θ : Sphere) : ℂ := ((G.phase.b q θ ^ r * F.f q θ : ℝ) : ℂ)

theorem weighted_zero : F.weighted 0 = F.symbol :=
  funext fun _ => funext fun _ => congrArg Complex.ofReal (one_mul _)

end SymbolData

/-- The three requirements on one cap. The first two hold for all ranks `k`, the radial data `v_i`
with `i = 0,1,2` and the lapse powers `r = -3,…,3`, with the mass of the original datum. The ray
norm uses the label chart of the centre. The third holds on every face of an angle in the cap. -/
structure ChordCap.ScalarBounds {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ}
    (c : ChordCap G h K) (F : SymbolData G) (A C : ℝ) : Prop where
  bulk : ∀ (e : SliceFrame G.slab), ∀ i ∈ Icc (0:ℤ) 2, ∀ k : ℕ, ∀ r ∈ Icc (-3:ℤ) 3,
    eLpNorm (c.signed e (-i) k (F.weighted r)) 2 G.dV ≤
      ENNReal.ofReal (rank A C h.c k * F.e * c.γ)
  ray : ∀ (e : SliceFrame G.slab), ∀ i ∈ Icc (0:ℤ) 2, ∀ k : ℕ, ∀ r ∈ Icc (-3:ℤ) 3,
    G.ray c.ν (c.signed e (-i) k (F.weighted r)) ≤ ENNReal.ofReal (rank A C h.c k * F.e * c.γ)
  own : ∀ θ ∈ c.cap, ∀ v, (⨆ t ∈ Icc 0 S, eLpNorm (fun x => F.f (t,x) θ) 2 (G.area t v θ)) +
    eLpNorm (fun q => F.f q θ) ⊤ (G.face v θ) ≤ ENNReal.ofReal (C * F.e)

/-- The scalar cap pair. The two caps are data of `st:fm137-1:physical-cap-input` with the same
slab, phases, charts, cutoff, label interval, size, power, scale, `c_*` and annular datum. Their
centres satisfy `r = √Λ |ν - ν'| ≥ 1`. -/
structure ScalarPair (κ : PairConstants) (G : ChartedSlab S Kg) where
  symbol : SymbolData G
  width : symbol.hi - symbol.lo ≤ κ.ℓ
  spectral : AnnularDatum
  cap : Fin 2 → PhysicalCap G symbol spectral κ.single
  separated : 1 ≤ √((2:ℝ) ^ spectral.j) * ‖(cap 0).ν.val - (cap 1).ν.val‖
  bounds : ∀ m, (cap m).ScalarBounds symbol κ.A κ.C

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G)

/-- The distance `θ₀ = |ν - ν'|` of the centres. -/
def gap : ℝ := ‖(P.cap 0).ν.val - (P.cap 1).ν.val‖

/-- The scaled distance `r = √Λ θ₀`. -/
def r : ℝ := √P.spectral.Λ * P.gap

/-- The radius `δ = c_* Λ^(-1/2)` of the caps. -/
def δ : ℝ := P.spectral.c / √P.spectral.Λ

/-- The weight `D_k = C₀ (A c_*)^k (1+k)⁴`. -/
def D (k : ℕ) : ℝ := rank κ.A κ.C P.spectral.c k

/-- The centre `ν` of the cap `m`. -/
def ν (m : Fin 2) : Sphere := (P.cap m).ν

/-- The closed cap `B_ν`. -/
def B (m : Fin 2) : Set Sphere := (P.cap m).cap

/-- The angular weight `η_ν` of the cap `m`. -/
def η (m : Fin 2) : Sphere → ℝ := (P.cap m).η

/-- The mass `γ_ν` of the original datum on the cap `m`. -/
def γ (m : Fin 2) : ℝ := (P.cap m).γ

/-- The cap `A_ν^k[X;v_i]` with the radial datum `v_i = (λ/Λ)^(-i) v`, in the components of a Borel
orthonormal frame. -/
def A {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (m : Fin 2) (e : SliceFrame G.slab)
    (i : ℤ) (k : ℕ) (X : Event → Sphere → W) : Event → PiLp 2 fun _ : Fin k → Fin 3 => W :=
  (P.cap m).signed e (-i) k X

theorem Λ_pos (h : AnnularDatum) : 0 < h.Λ := pow_pos two_pos _

theorem one_le_Λ (h : AnnularDatum) : 1 ≤ h.Λ := one_le_pow₀ one_le_two

theorem δ_eq (m : Fin 2) : (P.cap m).datum.δ = P.δ := rfl

theorem mem_B {m : Fin 2} {θ : Sphere} : θ ∈ P.B m ↔ ‖θ.val - (P.ν m).val‖ ≤ P.δ :=
  (P.cap m).mem_cap

theorem one_le_r : 1 ≤ P.r := P.separated

theorem gap_pos : 0 < P.gap := by
  have h : 0 < √P.spectral.Λ * P.gap := zero_lt_one.trans_le P.one_le_r
  exact (pos_iff_pos_of_mul_pos h).mp (Real.sqrt_pos.mpr (Λ_pos _))

theorem gap_le : P.gap ≤ 2 := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]
  norm_num

theorem D_pos (k : ℕ) : 0 < P.D k := by
  have h₁ := zero_lt_one.trans_le κ.one_le_A
  have h₂ := zero_lt_one.trans_le κ.one_le_C
  have h₃ := P.spectral.c_pos
  unfold D rank
  positivity

/-- The pair with the roles of the centres exchanged. -/
def swap : ScalarPair κ G where
  symbol := P.symbol
  width := P.width
  spectral := P.spectral
  cap m := P.cap m.rev
  separated := P.separated.trans_eq (congrArg _ (norm_sub_rev _ _))
  bounds m := P.bounds m.rev

theorem swap_swap : P.swap.swap = P := by
  have h : (fun m => P.cap m.rev.rev) = P.cap := funext fun m => congrArg P.cap (Fin.rev_rev m)
  cases P
  simp only [swap] at h ⊢
  congr

theorem swap_eq : P.swap.gap = P.gap ∧ P.swap.r = P.r ∧ P.swap.δ = P.δ ∧ P.swap.D = P.D ∧
    ∀ m, P.swap.ν m = P.ν m.rev ∧ P.swap.B m = P.B m.rev ∧ P.swap.η m = P.η m.rev ∧
      P.swap.γ m = P.γ m.rev := by
  have h : P.swap.gap = P.gap := norm_sub_rev _ _
  exact ⟨h,congrArg (√P.spectral.Λ * ·) h,rfl,rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

end ScalarPair

end Curvature.Aggregation.CapInputs
