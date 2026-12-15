module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import InfiniteFamily

namespace Solution
open InfiniteFamily

@[expose] public section

theorem t1_infinite_family_cgr_beat : Challenge.T1_InfiniteFamilyCGRBeatStmt :=
  InfiniteFamily.t1_infinite_family_cgr_beat

theorem t2_c25_new_world_record : Challenge.T2_C25NewRecordStmt :=
  InfiniteFamily.t_c25_world_record

theorem t3_c41_world_record : Challenge.T3_C41WorldRecordStmt :=
  InfiniteFamily.t_c41_world_record

theorem t4_c57_world_record : Challenge.T4_C57WorldRecordStmt :=
  InfiniteFamily.t_c57_world_record

theorem t5_c73_world_record : Challenge.T5_C73WorldRecordStmt :=
  InfiniteFamily.t_c73_world_record

end
end Solution
