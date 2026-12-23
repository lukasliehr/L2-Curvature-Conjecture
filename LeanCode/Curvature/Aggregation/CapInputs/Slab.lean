import Curvature.Aggregation.CapInputs.Amplitude
import Curvature.Aggregation.CapInputs.LabelProducts
import Curvature.Optical.HessianProjection.Setting
import Curvature.TransportCap.Physical

/-!
# Physical caps on a charted product slab

The data of `st:fm137-1:physical-cap-input`. The normal product `[0,S] × ℝ³` carries a positive
phase and the label charts of all angles. The symbol is `f = χ₀ τ (b - 1)^p`, the spectral datum
lives on the annulus of `Λ = 2^j`, and the closed cap has the radius `c_* Λ^(-1/2)`. The constants
of the estimates are parameters, chosen before the datum, the scale, the power and the centre.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (OpticalSlab slabVolume sectionArea)
open Optical.NormalData (Event)
open TransportCap (CapData SliceFrame rank)

/-- The product `[0,S] × ℝ³` with a real eikonal family and the label charts of all angles. The
section metric is between `Kg⁻¹` and `Kg` in the labels, and `|b - 1| ≤ κ₀/2` with `κ₀ = 1/64`. -/
structure ChartedSlab (S Kg : ℝ) extends OpticalSlab S Space where
  height_le : S ≤ 1
  one_le : 1 ≤ Kg
  n_mem : ∀ q : Event, q.1 ∈ Icc 0 S → slab.n q ∈ Icc (1/2 : ℝ) 1
  near : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, |phase.b q θ - 1| ≤ 1 / 64 / 2
  charts : LabelCharts phase Kg

namespace ChartedSlab

variable {S Kg : ℝ} (G : ChartedSlab S Kg)

theorem b_mem {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    G.phase.b q θ ∈ Icc (1/2 : ℝ) (5/4) := by
  have h := abs_le.mp (G.near q hq θ)
  constructor <;> linarith [h.1,h.2]

/-- The phases as a family of `st:fm139-1:cap-data`. -/
def family : TransportCap.Family S Space Space :=
  .ofOptical G.toOpticalSlab G.height_le G.n_mem fun _ hq θ => G.b_mem hq θ

/-- The normal `N_ω = -b_ω ∇u_ω`. -/
def N (q : Event) (θ : Sphere) : Space := Optical.PhaseSlab.normal G.phase q θ

/-- The true volume `dV = n dt dμ_t`. -/
def dV : Measure Event := slabVolume G.slab

/-- The measure `dt dA_t` on the face `H_{v,ω}`. -/
def face (v : ℝ) (θ : Sphere) : Measure Event := Optical.PhaseSlab.face G.phase v θ

/-- The area `dA_t` of the section of `Σ_t` at the label `v`. -/
def area (t v : ℝ) (θ : Sphere) : Measure Space := sectionArea G.phase t v θ

/-- The supremum of the `L^d(dt dA_t)` norms over the angles in `B` and all faces. -/
def own {W : Type*} [NormedAddCommGroup W] (B : Set Sphere) (d : ℝ≥0∞)
    (X : Event → Sphere → W) : ℝ≥0∞ :=
  ⨆ θ ∈ B, ⨆ v, eLpNorm (fun q => X q θ) d (G.face v θ)

/-- The length of the section derivative `d_P f` at the angle `ω`. -/
def gradP (θ : Sphere) (f : Event → ℝ) (q : Event) : ℝ :=
  Canonical.len G.slab q (one (Canonical.screenD G.phase q θ f))

/-- The ray norm `L²(dz_ω; L^∞(dt))` in the label chart of `ω`. -/
def ray {W : Type*} [ENorm W] (θ : Sphere) (F : Event → W) : ℝ≥0∞ := (G.charts.chart θ).R F

end ChartedSlab

/-- The smooth cutoff in the normal labels, one on `|x| ≤ R` and zero on `|x| ≥ 2R`. -/
structure LabelCutoff where
  R : ℝ
  pos : 0 < R
  χ₀ : Space → ℝ
  smooth : ContDiff ℝ ∞ χ₀
  mem : ∀ x, χ₀ x ∈ Icc (0:ℝ) 1
  one : ∀ x, ‖x‖ ≤ R → χ₀ x = 1
  zero : ∀ x, 2 * R ≤ ‖x‖ → χ₀ x = 0

variable {S Kg : ℝ}

/-- The parameters of the symbol `f = χ₀ τ (b - 1)^p` and a closed interval `[lo,hi]` of labels off
which it vanishes. -/
structure SymbolData (G : ChartedSlab S Kg) extends LabelCutoff where
  η : ℝ
  η_mem : η ∈ Ioc (0:ℝ) (1/64)
  p : ℕ
  lo : ℝ
  hi : ℝ
  lo_le : lo ≤ hi
  off : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, G.phase.phase θ q ∉ Icc lo hi →
    traceAmplitude G.phase (fun q => χ₀ q.2) p q θ = 0

namespace SymbolData

variable {G : ChartedSlab S Kg} (F : SymbolData G)

/-- The size `e = η κ₀^p`. -/
def e : ℝ := F.η * (1 / 64) ^ F.p

/-- The symbol `f = χ₀ τ (b - 1)^p`. -/
def f : Event → Sphere → ℝ := traceAmplitude G.phase (fun q => F.χ₀ q.2) F.p

/-- The symbol with complex values. -/
def symbol (q : Event) (θ : Sphere) : ℂ := (F.f q θ : ℂ)

theorem e_pos : 0 < F.e := mul_pos F.η_mem.1 (pow_pos (by norm_num) _)

end SymbolData

/-- The scale `Λ = 2^j`, the cap constant `c_*` and the datum on the annulus `Λ/2 ≤ |ξ| ≤ 2Λ`. -/
structure AnnularDatum where
  j : ℕ
  c : ℝ
  c_pos : 0 < c
  c_le : c ≤ 1
  v : Space → ℂ
  borel : Measurable v
  square : MemLp v 2 volume
  annular : ∀ ξ, ‖ξ‖ ∉ Icc ((2:ℝ) ^ j / 2) (2 * 2 ^ j) → v ξ = 0

/-- The scale `Λ = 2^j`. -/
def AnnularDatum.Λ (h : AnnularDatum) : ℝ := 2 ^ h.j

/-- A centre with a Borel weight on the closed cap of radius `c_* Λ^(-1/2)`. -/
structure WeightedCap (h : AnnularDatum) where
  ν : Sphere
  η : Sphere → ℝ
  borel_η : Measurable η
  mem_η : ∀ θ, η θ ∈ Icc (0:ℝ) 1
  off_cap : ∀ θ ∉ closedBall ν (h.c / √((2:ℝ) ^ h.j)), η θ = 0

namespace WeightedCap

variable {h : AnnularDatum} (c : WeightedCap h)

/-- The radial data of `st:fm139-1:cap-data`. -/
def datum : TransportCap.Datum where
  ν := c.ν
  Λ := 2 ^ h.j
  c := h.c
  one_le := one_le_pow₀ one_le_two
  pos := h.c_pos
  le_one := h.c_le
  η := c.η
  borel_η := c.borel_η
  mem_η := c.mem_η
  off_cap := c.off_cap
  h₀ := h.v
  borel_h := h.borel
  square := h.square
  annular := h.annular

/-- The closed cap `B_ν`. -/
def cap : Set Sphere := c.datum.cap

/-- The mass `γ_ν = (∫ η_ν |v|² dξ)^(1/2)`. -/
def γ : ℝ := c.datum.γ

theorem mem_cap {θ : Sphere} : θ ∈ c.cap ↔ ‖θ.val - c.ν.val‖ ≤ c.datum.δ := by
  rw [cap,TransportCap.Datum.cap,mem_closedBall,Subtype.dist_eq,dist_eq_norm]
  rfl

theorem center_mem : c.ν ∈ c.cap := mem_closedBall_self c.datum.δ_pos.le

theorem cap_measurable : MeasurableSet c.cap := isClosed_closedBall.measurableSet

end WeightedCap

/-- A weighted cap on which the chords of the normals are at most `K` times those of the angles. -/
structure ChordCap (G : ChartedSlab S Kg) (h : AnnularDatum) (K : ℝ) extends WeightedCap h where
  one_le : 1 ≤ K
  chord : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ toWeightedCap.cap,
    G.slab.length q (G.N q θ - G.N q ν) ≤ K * ‖θ.val - ν.val‖

namespace ChordCap

variable {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ} (c : ChordCap G h K)

/-- The increment `w_ω = Λ^(1/2) (N_ω - N_ν)`. -/
def w (q : Event) (θ : Sphere) : Space := √((2:ℝ) ^ h.j) • (G.N q θ - G.N q c.ν)

theorem w_le {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ c.cap) :
    G.slab.length q (c.w q θ) ≤ K * h.c := by
  have hs : 0 < √((2:ℝ) ^ h.j) := Real.sqrt_pos.mpr (by positivity)
  have h₁ : √((2:ℝ) ^ h.j) * c.datum.δ = h.c := mul_div_cancel₀ _ hs.ne'
  rw [w,TransportCap.slice_length_smul,abs_of_pos hs]
  calc √((2:ℝ) ^ h.j) * G.slab.length q (G.N q θ - G.N q c.ν) ≤
      √((2:ℝ) ^ h.j) * (K * c.datum.δ) := mul_le_mul_of_nonneg_left
        ((c.chord q hq θ hθ).trans (mul_le_mul_of_nonneg_left (c.mem_cap.mp hθ)
          (zero_le_one.trans c.one_le))) hs.le
    _ = K * h.c := by rw [mul_left_comm,h₁]

/-- The cap data of `st:fm139-1:cap-data`, with the chord constant as the bound for `w`. -/
def capData : CapData S Space Space where
  toFamily := G.family
  toDatum := c.datum
  K := K
  one_le_K := c.one_le
  w := c.w
  borel_w := by
    have hN := TransportCap.borel_normal G.phase
    exact TransportCap.BorelVector.increment (hN.change measurable_id fun _ _ => mem_univ _)
      (hN.change (j := fun _ => c.ν) measurable_const fun _ _ => mem_univ _) (√((2:ℝ) ^ h.j))
  bound_w _ hq _ hθ := c.w_le hq hθ

/-- The cap `A_ν^k[X]` with the radial datum `(λ/Λ)^a v`, in the components of a Borel orthonormal
frame of the slices. The symbols have values in any finite-dimensional space. -/
def signed {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (e : SliceFrame G.slab) (a : ℤ)
    (k : ℕ) (X : Event → Sphere → W) : Event → PiLp 2 fun _ : Fin k → Fin 3 => W :=
  (c.capData.operator e).signed a k X

end ChordCap

/-- The chord constant `K_ch` and the constants `A ≥ K_ch`, `C ≥ 1` of the cap estimates. -/
structure SingleConstants where
  K : ℝ
  A : ℝ
  C : ℝ
  one_le_K : 1 ≤ K
  K_le_A : K ≤ A
  one_le_C : 1 ≤ C

/-- The estimates of `st:fm137-1:physical-cap-input` on the sections of the cap, pointwise, and for
the caps of all ranks with the four radial inputs. The mass is the one of the original datum. -/
structure ChordCap.Estimates {G : ChartedSlab S Kg} {h : AnnularDatum} {κ : SingleConstants}
    (c : ChordCap G h κ.K) (F : SymbolData G) : Prop where
  section_le : ∀ t ∈ Icc 0 S, ∀ v, ∀ θ ∈ c.cap,
    eLpNorm (fun x => F.f (t,x) θ) 2 (G.area t v θ) +
      eLpNorm (fun x => G.gradP θ (fun q => F.f q θ) (t,x)) 2 (G.area t v θ) ≤
        ENNReal.ofReal (κ.C * F.e)
  sup_le : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |F.f q θ| ≤ κ.C * F.e
  cap_le : ∀ (e : SliceFrame G.slab), ∀ a ∈ Icc (-2:ℤ) 1, ∀ k : ℕ,
    eLpNorm (c.signed e a k F.symbol) 2 G.dV + G.ray c.ν (c.signed e a k F.symbol) ≤
      ENNReal.ofReal (rank κ.A κ.C h.c k * F.e * c.γ)

/-- The physical cap of `st:fm137-1:physical-cap-input`. -/
structure PhysicalCap (G : ChartedSlab S Kg) (F : SymbolData G) (h : AnnularDatum)
    (κ : SingleConstants) extends ChordCap G h κ.K where
  estimates : toChordCap.Estimates F

end Curvature.Aggregation.CapInputs
