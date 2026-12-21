import Curvature.WaveAtlas.Construction.Regions
import Curvature.WaveAtlas.InitialForms
import Curvature.WaveAtlas.Product

/-!
# One simultaneous family of filled solutions

Step 1 of Theorem 132.29. The very same solutions serve at every
order and every translated chart. In particular there is one end
solution for each datum.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
open Einstein (point spacetime spacePart)
open Einstein.Filled (Packet Data required)
open Einstein.Iteration (openSlab isOpen_openSlab)
local notation "S₃" => 𝓘(ℝ,X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} (c : Constants L Λ M) (P : Input L A Λ M B)

abbrev First (α : A) (i : L.Patches) := L.cutoffs.first (P.g α) i
abbrev Second (α : A) (i : L.Patches) := L.cutoffs.second (P.k α) i

def Filled (α : A) (i : L.Patches) (G : Einstein.X → Einstein.Sym 4) :=
  Packet c.lower c.aW (c.K * Einstein.Filled.N (First P α i) (Second P α i))
    (fun n j => c.high n j (L.cutoffs.fillOrder M B (required n j)))
    (First P α i) (Second P α i) G

theorem data (α : A) (i : L.Patches) :
    Data Λ (L.cutoffs.fillSize M) (L.cutoffs.fillOrder M B) (First P α i) (Second P α i) := by
  obtain ⟨d,h₀,h₁,_⟩ := P.cut.2.2.2.2 α i
  exact ⟨d.patch,d.bounds,d.weighted,d.second,fun j => (h₁ j).1,fun j => (h₁ j).2.1,h₀,
    fun j => (h₁ j).2.2⟩

theorem solve (α : A) (i : L.Patches) : ∃ G, Filled c P α i G :=
  c.solve (L.cutoffs.fillOrder M B) (L.cutoffs.fillOrder_low M B le_rfl) _ _ (data P α i)

theorem low_bound (α : A) (i : L.Patches) :
    c.K * Einstein.Filled.N (First P α i) (Second P α i) ≤ c.S :=
  (mul_le_mul_of_nonneg_left ((data P α i).N_le
    (L.cutoffs.fillOrder_low M B le_rfl)) c.bound.le).trans (le_add_of_nonneg_left zero_le_one)

theorem patch (α : A) (i : L.Patches) {G : Einstein.X → Einstein.Sym 4}
    (h : Filled c P α i G) :
    Patch Λ c.T c.J (Domains.Ω r R i) (First P α i) (Second P α i) G := by
  unfold Filled at h
  have hs := h.solves.smooth.mono c.sub
  have hd := c.data h.data
  have hf := initial_forms (by linarith [c.T_mem.1]) (data P α i).patch hs hd
  have hv := h.vacuum _ (Domains.O r R i).isOpen (P.cut.2.2.2.2 α i).2.2.2.2
  refine ⟨c.lower,c.T_mem,c.J_ge,hs,fun _ hz =>
    Einstein.Filled.K_subset c.lower (h.values (c.sub hz)),hd,hf.1,hf.2,
    fun _ hz => (hv _ (c.strict i hz)).1,fun _ hz => (hv _ (c.strict i hz)).2,?_⟩
  intro z hz
  have ht := c.in_wave (t := z 0) hz
  exact (JetBounds.pointwise (h.high 1 le_rfl 2 (by norm_num)) ht (spacePart z)
    (h.table.first.continuous _ ht)).trans (c.J_bound B)

structure Family where
  Q : PatchFamily P L.cutoffs c.T c.J
  packet : ∀ α i, Packet c.lower c.aW (c.K * Einstein.Filled.N (First P α i) (Second P α i))
    (fun n j => c.high n j (L.cutoffs.fillOrder M B (required n j)))
    (First P α i) (Second P α i) (Q.G α i)
  product : ∀ α, Q.Product c.a c.a_pos α

theorem family : Nonempty (Family c P) := by
  choose G hG using solve c P
  let Q : PatchFamily P L.cutoffs c.T c.J :=
    ⟨c.T_mem,c.J_ge,G,fun α i => patch c P α i (hG α i)⟩
  exact ⟨⟨Q,hG,fun α => (Q.product c.T_speed c.a_pos rfl α).some⟩⟩

end Curvature.WaveAtlas.Construction
